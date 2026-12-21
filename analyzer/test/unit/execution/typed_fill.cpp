// Standalone numerical-engine regression: no compiler or CIRSem models.
#include <ikos/analyzer/analysis/execution_engine/numerical.hpp>
#include <ikos/ar/semantic/bundle.hpp>
#include <ikos/ar/semantic/context.hpp>
#include <ikos/core/domain/exception/exception.hpp>
#include <ikos/core/domain/lifetime/separate_domain.hpp>
#include <ikos/core/domain/machine_int/interval.hpp>
#include <ikos/core/domain/memory/value.hpp>
#include <ikos/core/domain/nullity/separate_domain.hpp>
#include <ikos/core/domain/scalar/composite.hpp>
#include <ikos/core/domain/uninitialized/separate_domain.hpp>
#include <iostream>
#include <stdexcept>

namespace ar = ikos::ar;
namespace core = ikos::core;
namespace a = ikos::analyzer;
using V = a::Variable*;
using M = a::MemoryLocation*;
using U = core::uninitialized::SeparateDomain< V >;
using I = core::machine_int::IntervalDomain< V >;
using N = core::nullity::SeparateDomain< V >;
using L = core::lifetime::SeparateDomain< M >;
using S = core::scalar::CompositeDomain< V, M, U, I, N >;
using Memory = core::memory::ValueDomain< V, M, a::VariableFactory*, S, L >;
using State = core::exception::ExceptionDomain< Memory >;
using Engine = a::NumericalExecutionEngine< State >;

void require(bool value, const char* message) {
  if (!value)
    throw std::runtime_error(message);
}

class Fixture {
  ar::Context arena_;
  ar::Bundle* bundle_ =
      ar::Bundle::create(arena_,
                         ar::DataLayout::create(ar::LittleEndian, {64, 8, 8}),
                         "x86_64-linux-gnu");
  a::MemoryFactory memory_;
  a::VariableFactory variables_{bundle_};
  a::LiteralFactory literals_{variables_, bundle_->data_layout()};
  a::CallContextFactory calls_;
  a::AnalysisOptions options_{.hardware_addresses =
                                  a::HardwareAddresses(bundle_)};
  a::Context context_{bundle_,
                      options_,
                      memory_,
                      variables_,
                      literals_,
                      calls_};
  ar::IntegerType* integer_ = ar::IntegerType::get(arena_, 64, core::Signed);
  ar::IntegerType* size_ = ar::IntegerType::size_type(bundle_);
  ar::Function* function_ =
      ar::Function::create(bundle_,
                           ar::FunctionType::get(arena_, integer_, {}, false),
                           "fill",
                           true);

  Memory domain(bool bottom) {
    return Memory(&variables_,
                  bottom ? S(U::bottom(), I::bottom(), N::bottom())
                         : S(U::top(), I::top(), N::top()),
                  bottom ? L::bottom() : L::top());
  }

public:
  Engine engine{State(domain(false), domain(true), domain(true)),
                context_,
                calls_.get_empty(),
                a::ExecutionEngine::NoOption};

  ar::IntegerConstant* integer(std::int64_t value) {
    return ar::IntegerConstant::get(arena_,
                                    integer_,
                                    core::MachineInt(value, 64, core::Signed));
  }
  ar::IntegerConstant* count(std::uint64_t value) {
    return ar::IntegerConstant::get(arena_,
                                    size_,
                                    core::MachineInt(value,
                                                     64,
                                                     core::Unsigned));
  }
  ar::InternalVariable* countRange(std::uint64_t low, std::uint64_t high) {
    auto* value = ar::InternalVariable::create(function_->body(), size_);
    engine.inv().normal().int_assign_nondet(variables_.get_internal(value));
    for (auto [predicate, bound] :
         {std::pair{ar::Comparison::UIGE, low}, {ar::Comparison::UILE, high}}) {
      auto condition = ar::Comparison::create(predicate, value, count(bound));
      engine.exec(condition.get());
    }
    return value;
  }
  ar::NullConstant* null() {
    return ar::NullConstant::get(arena_,
                                 ar::PointerType::get(arena_, integer_));
  }
  ar::InternalVariable* uninitializedCount() {
    return ar::InternalVariable::create(function_->body(), size_);
  }
  ar::InternalVariable* either(ar::Value* first, ar::Value* second) {
    auto* result =
        ar::InternalVariable::create(function_->body(), first->type());
    auto left = ar::Assignment::create(result, first);
    engine.exec(left.get());
    auto saved = engine.inv();
    auto right = ar::Assignment::create(result, second);
    engine.exec(right.get());
    engine.inv().join_with(saved);
    return result;
  }
  ar::LocalVariable* allocate() {
    auto* storage =
        ar::LocalVariable::create(function_,
                                  ar::PointerType::get(arena_, integer_),
                                  8);
    auto allocation = ar::Allocate::create(storage, integer_, count(4));
    engine.exec(allocation.get());
    return storage;
  }
  ar::InternalVariable* at(ar::Value* base, std::uint64_t bytes) {
    auto* result =
        ar::InternalVariable::create(function_->body(), base->type());
    auto shift =
        ar::PointerShift::create(result,
                                 base,
                                 {{core::MachineInt(1, 64, core::Unsigned),
                                   count(bytes)}});
    engine.exec(shift.get());
    return result;
  }
  void store(ar::Value* pointer, std::int64_t value) {
    auto write = ar::Store::create(pointer, integer(value), 8, false);
    engine.exec(write.get());
  }
  bool equals(ar::Value* pointer, std::int64_t value) {
    auto* result = ar::InternalVariable::create(function_->body(), integer_);
    auto read = ar::Load::create(result, pointer, 8, false);
    engine.exec(read.get());
    return !engine.inv().is_normal_flow_bottom() &&
           engine.inv().normal().uninit_is_initialized(
               variables_.get_internal(result)) &&
           engine.inv()
                   .normal()
                   .int_to_interval(variables_.get_internal(result))
                   .singleton() == core::MachineInt(value, 64, core::Signed);
  }
  bool fill(ar::Value* pointer, ar::Value* length, std::int64_t value) {
    return engine.exec_fill(pointer, integer(value), length);
  }
};

int main() {
  constexpr auto marker = INT64_MIN;
  {
    Fixture f;
    auto* storage = f.allocate();
    auto* first = f.at(storage, 0);
    auto* second = f.at(storage, 8);
    auto* outside = f.at(storage, 24);
    f.store(first, 7);
    f.store(second, 8);
    f.store(outside, 9);
    require(f.fill(first, f.count(2), marker), "typed fill accepted");
    require(f.equals(first, marker) && f.equals(second, marker),
            "64-bit value is repeated, not its low byte");
    require(f.equals(outside, 9), "outside cell preserved");
    f.store(first, 4);
    require(f.equals(first, 4) && f.equals(second, marker),
            "later write independent");
    require(f.fill(first, f.count(0), 2) && f.equals(first, 4),
            "empty fill no-op");
  }
  {
    Fixture f;
    auto* storage = f.allocate();
    auto* first = f.at(storage, 0);
    auto* second = f.at(storage, 8);
    f.store(first, 5);
    f.store(second, 6);
    require(f.fill(first, f.countRange(1, 2), marker),
            "symbolic count accepted");
    require(f.equals(first, marker), "mandatory prefix is filled");
    require(!f.equals(second, marker) && !f.equals(second, 6),
            "optional suffix keeps both alternatives");
  }
  {
    Fixture f;
    auto* storage = f.allocate();
    auto* first = f.at(storage, 0);
    f.store(first, 5);
    require(f.fill(first, f.countRange(0, 2), marker),
            "possibly empty fill accepted");
    require(!f.equals(first, marker) && !f.equals(first, 5),
            "zero-length alternative preserved");
  }
  {
    Fixture f;
    auto* storage = f.allocate();
    auto* first = f.at(storage, 0);
    auto* second = f.at(storage, 8);
    auto* outside = f.at(storage, 24);
    f.store(first, 5);
    f.store(second, 6);
    f.store(outside, 9);
    require(f.fill(f.at(storage, 4), f.count(1), marker),
            "unaligned fill accepted");
    require(!f.equals(first, 5) && !f.equals(second, 6),
            "partially overwritten cells forgotten");
    require(f.equals(outside, 9), "unaligned fill preserves unrelated cells");
  }
  {
    Fixture f;
    auto* storage = f.allocate();
    auto* first = f.at(storage, 0);
    f.store(first, 5);
    require(f.fill(first, f.count(UINT64_MAX), marker),
            "overflow handled conservatively");
    require(!f.equals(first, 5) && !f.equals(first, marker),
            "overflow cannot retain definite cells");
  }
  {
    Fixture f;
    auto* first = f.at(f.allocate(), 0);
    require(f.fill(first, f.count(2), marker), "unmaterialized range accepted");
    require(!f.equals(first, marker),
            "sparse domain does not claim an unstored range summary");
  }
  {
    Fixture f;
    auto* first = f.at(f.allocate(), 0);
    auto* second = f.at(f.allocate(), 0);
    f.store(first, 5);
    f.store(second, 6);
    require(f.fill(f.either(first, second), f.count(1), marker),
            "multiple targets accepted conservatively");
    require(!f.equals(first, marker) && !f.equals(first, 5) &&
                !f.equals(second, marker) && !f.equals(second, 6),
            "possible targets receive weak updates");
  }
  {
    Fixture f;
    auto* first = f.at(f.allocate(), 0);
    f.store(first, 5);
    require(f.fill(f.null(), f.count(0), marker),
            "empty fill needs no dereference");
    require(!f.fill(f.null(), f.countRange(0, 1), marker),
            "possible dereference of null is not silently executed");
    require(!f.fill(first, f.integer(1), marker),
            "signed count is not silently converted");
    require(!f.fill(first, f.uninitializedCount(), marker) &&
                f.equals(first, 5),
            "unsupported count cannot silently execute a fill");
    auto before = f.engine.inv();
    require(f.fill(first, f.count(1), marker), "branch fill accepted");
    f.engine.inv().join_with(before);
    require(!f.equals(first, marker) && !f.equals(first, 5),
            "guarded fill does not become unconditional after join");
  }
  std::cout << "IKOS typed-fill controls passed\n";
}
