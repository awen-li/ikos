#pragma once

#include <algorithm>
#include <cstddef>
#include <deque>
#include <map>
#include <set>
#include <stdexcept>
#include <utility>

#include <ikos/core/domain/abstract_domain.hpp>

namespace ikos {
namespace core {

/// Update a caller-owned invariant table. A full table still accepts joins.
/// Join and comparison finish before publication. Equivalent joins can carry
/// descriptive data, so publish them without requesting another visit.
enum class InvariantUpdate { Limit, Inserted, Grew, Stable };

template < typename Node, typename Value, typename Join, typename Leq >
InvariantUpdate update_invariant(std::map< Node, Value >& states,
                                 std::size_t limit,
                                 const Node& node,
                                 const Value& input,
                                 Join&& join,
                                 Leq&& leq) {
  auto it = states.lower_bound(node);
  if (it == states.end() || states.key_comp()(node, it->first)) {
    if (states.size() >= limit)
      return InvariantUpdate::Limit;
    states.emplace_hint(it, node, input);
    return InvariantUpdate::Inserted;
  }
  const Value& previous = it->second;
  Value joined = join(previous, input);
  const bool grew = !leq(static_cast< const Value& >(joined), previous);
  it->second = std::move(joined);
  return grew ? InvariantUpdate::Grew : InvariantUpdate::Stable;
}

/// Dynamic scheduling for clients that own their invariant table. The visitor
/// schedules a node when its input grows or new outgoing edges are available.
template < typename Node >
class DynamicWorklist {
  std::deque< Node > _work;
  std::set< Node > _queued;
  enum class Phase { Idle, Running, Ordering, Failed };
  Phase _phase = Phase::Idle;

  void require_idle() const {
    if (_phase != Phase::Idle)
      throw std::logic_error("Invalid dynamic iteration");
  }

public:
  enum class Order { FIFO, LIFO };

  // Reorder a frozen batch between runs. Keep membership authoritative even
  // if the ordering callback throws or returns an invalid permutation.
  template < typename Arrange >
  void reorder(Arrange&& arrange) {
    require_idle();
    std::deque< Node > ordered;
    _phase = Phase::Ordering;
    try {
      arrange(static_cast< const std::set< Node >& >(_queued), ordered);
      if (ordered.size() != _queued.size() ||
          std::set< Node >(ordered.begin(), ordered.end()) != _queued)
        throw std::logic_error("Invalid pending permutation");
      _work.swap(ordered);
    } catch (...) {
      _phase = Phase::Idle;
      throw;
    }
    _phase = Phase::Idle;
  }

  bool schedule(const Node& node) {
    if (_phase == Phase::Ordering)
      throw std::logic_error("Cannot schedule during reorder");
    if (failed())
      throw std::logic_error("Reset failed iteration first");
    const auto inserted = _queued.insert(node);
    if (!inserted.second)
      return false;
    try {
      _work.push_back(node);
    } catch (...) {
      _queued.erase(inserted.first);
      throw;
    }
    return true;
  }

  const std::deque< Node >& pending() const { return _work; }
  bool failed() const { return _phase == Phase::Failed; }
  bool converged() const { return _phase == Phase::Idle && _work.empty(); }

  void clear() {
    if (_phase == Phase::Running || _phase == Phase::Ordering)
      throw std::logic_error("Cannot reset active dynamic iteration");
    _work.clear();
    _queued.clear();
    _phase = Phase::Idle;
  }

  template < typename Visit >
  std::size_t run(std::size_t budget,
                  Visit&& visit,
                  Order order = Order::FIFO) {
    require_idle();
    _phase = Phase::Running;
    std::size_t visits = 0;
    try {
      while (visits < budget && !_work.empty()) {
        const Node node = order == Order::FIFO ? _work.front() : _work.back();
        if (order == Order::FIFO)
          _work.pop_front();
        else
          _work.pop_back();
        _queued.erase(node);
        visit(node);
        ++visits;
      }
    } catch (...) {
      _phase = Phase::Failed;
      _work.clear();
      _queued.clear();
      throw;
    }
    _phase = Phase::Idle;
    return visits;
  }

  // Freeze the pending order for each batch. Work discovered during visits
  // waits for the next batch. A new call orders the remaining work afresh.
  template < typename Visit, typename Arrange >
  std::size_t run_batches(std::size_t budget,
                          Visit&& visit,
                          Arrange&& arrange) {
    require_idle();
    std::size_t visits = 0;
    while (visits < budget && !_work.empty()) {
      const auto count = _work.size();
      if (count > 1)
        reorder(arrange);
      visits += run(std::min(budget - visits, count), visit);
    }
    return visits;
  }
};

/// Ascending iteration over a caller-owned, monotonically growing graph.
///
/// Seed entries with propagate(). Each visit enumerates the current outgoing
/// edges and propagates their contributions. If a new edge is discovered for
/// an already visited source, call revisit(source). An unreached source will
/// enumerate its edges on first arrival. No graph or WTO snapshot is needed.
///
/// Transfers must be monotone and repeatable. Finite ascending chains and
/// finite discovery imply termination. For other domains a visit limit bounds
/// each run. Removing edges or retracting contributions requires a fresh run.
template < typename Node, typename Value >
class DynamicFwdFixpointIterator {
  static_assert(IsAbstractDomain< Value >::value, "Expected an IKOS domain");

  std::map< Node, Value > _states;
  DynamicWorklist< Node > _scheduler;

public:
  enum class Merge { SkipSubsumed, Materialize };

  // Materialize retains descriptive data outside the lattice order.
  // Only strict abstract growth should schedule another visit.
  void propagate(const Node& node,
                 Value contribution,
                 Merge merge = Merge::SkipSubsumed) {
    if (_scheduler.failed())
      throw std::logic_error("Reset failed iteration first");
    contribution.normalize();
    if (contribution.is_bottom()) {
      return;
    }
    if (merge == Merge::Materialize) {
      const auto change = update_invariant(
          _states,
          _states.max_size(),
          node,
          contribution,
          [](Value joined, const Value& incoming) {
            joined.join_with(incoming);
            joined.normalize();
            return joined;
          },
          [](const Value& joined, const Value& old) {
            return joined.leq(old);
          });
      if (change == InvariantUpdate::Limit)
        throw std::length_error("Invariant table full");
      if (change != InvariantUpdate::Stable)
        _scheduler.schedule(node);
      return;
    }
    auto it = this->_states.lower_bound(node);
    if (it == this->_states.end() ||
        this->_states.key_comp()(node, it->first)) {
      it = this->_states.emplace_hint(it, node, std::move(contribution));
    } else {
      if (contribution.leq(it->second)) {
        return;
      }
      it->second.join_with(std::move(contribution));
      it->second.normalize();
    }
    this->_scheduler.schedule(it->first);
  }

  void revisit(const Node& node) {
    auto it = this->_states.find(node);
    if (it != this->_states.end()) {
      this->_scheduler.schedule(it->first);
    }
  }

  const Value& pre(const Node& node) const { return _states.at(node); }
  const std::deque< Node >& pending() const { return _scheduler.pending(); }
  bool converged() const { return _scheduler.converged(); }

  void clear() {
    _scheduler.clear();
    _states.clear();
  }

  template < typename Visit >
  std::size_t run(std::size_t budget, Visit&& visit) {
    try {
      return _scheduler.run(budget, [&](const Node& node) {
        const Value input = _states.at(node);
        visit(node, input);
      });
    } catch (...) {
      if (_scheduler.failed())
        _states.clear();
      throw;
    }
  }
};

} // namespace core
} // namespace ikos
