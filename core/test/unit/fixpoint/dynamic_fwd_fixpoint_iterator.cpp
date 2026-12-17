#define BOOST_TEST_MODULE test_dynamic_fwd_fixpoint_iterator
#define BOOST_TEST_DYN_LINK
#include <boost/test/unit_test.hpp>
#include <ikos/core/fixpoint/dynamic_fwd_fixpoint_iterator.hpp>
#include <ikos/core/value/numeric/interval.hpp>

using Value = ikos::core::numeric::ZInterval;
using Iterator = ikos::core::DynamicFwdFixpointIterator< int, Value >;

BOOST_AUTO_TEST_CASE(late_cycle) {
  Iterator it;
  it.propagate(0, Value(0));
  bool back_edge = false;
  std::map< int, unsigned > visits;
  auto step = [&](int node, const Value& input) {
    ++visits[node];
    if (node < 2) {
      it.propagate(node + 1, input);
    } else if (back_edge) {
      it.propagate(1, Value(1));
    }
  };
  BOOST_CHECK_EQUAL(it.run(0, step), 0u);
  BOOST_CHECK(!it.converged());
  BOOST_CHECK_EQUAL(it.run(3, step), 3u);
  BOOST_CHECK(it.converged());
  BOOST_CHECK(it.pre(2).equals(Value(0)));
  back_edge = true;
  it.revisit(2);
  it.revisit(2);
  BOOST_CHECK_EQUAL(it.pending().size(), 1u);
  BOOST_CHECK_EQUAL(it.run(1, step), 1u);
  BOOST_REQUIRE_EQUAL(it.pending().size(), 1u);
  BOOST_CHECK_EQUAL(it.pending().front(), 1);
  BOOST_CHECK_EQUAL(it.run(2, step), 2u);
  BOOST_CHECK(it.converged());
  BOOST_CHECK_EQUAL(visits[0], 1u);
  BOOST_CHECK(it.pre(1).equals(Value(0).join(Value(1))));
  BOOST_CHECK(it.pre(2).equals(it.pre(1)));
}

BOOST_AUTO_TEST_CASE(growth_during_visit) {
  Iterator it;
  it.revisit(1);
  it.propagate(1, Value::bottom());
  BOOST_CHECK(it.pending().empty());
  it.propagate(0, Value(0));
  auto step = [&](int node, const Value& input) {
    if (node == 0) {
      it.propagate(0, Value(1));
      it.propagate(1, input);
      it.propagate(1, Value(2));
    }
  };
  BOOST_CHECK_EQUAL(it.run(1, step), 1u);
  BOOST_CHECK_EQUAL(it.pending().size(), 2u);
  BOOST_CHECK_EQUAL(it.run(2, step), 2u);
  BOOST_CHECK(it.converged());
  BOOST_CHECK(it.pre(1).equals(Value(0).join(Value(2))));
}

BOOST_AUTO_TEST_CASE(interrupted_visit) {
  Iterator it;
  it.propagate(0, Value(0));
  auto fail = [&](int, const Value& input) {
    it.propagate(1, input);
    throw std::runtime_error("stop");
  };
  BOOST_CHECK_THROW(it.run(1, fail), std::runtime_error);
  BOOST_CHECK(!it.converged());
  BOOST_CHECK(it.pending().empty());
  BOOST_CHECK_THROW(it.pre(1), std::out_of_range);
  BOOST_CHECK_THROW(it.propagate(0, Value(0)), std::logic_error);
  it.clear();
  it.propagate(0, Value(7));
  BOOST_CHECK_EQUAL(it.run(1, [](int, const Value&) {}), 1u);
  BOOST_CHECK(it.converged());
  BOOST_CHECK(it.pre(0).equals(Value(7)));
}

BOOST_AUTO_TEST_CASE(external_state_fifo) {
  ikos::core::DynamicWorklist< int > work;
  BOOST_CHECK(work.schedule(1));
  BOOST_CHECK(!work.schedule(1));
  BOOST_CHECK_EQUAL(work.run(1,
                             [&](int node) {
                               BOOST_CHECK_EQUAL(node, 1);
                               BOOST_CHECK(!work.converged());
                               BOOST_CHECK(work.schedule(2));
                               BOOST_CHECK(work.schedule(node));
                               BOOST_CHECK(!work.schedule(2));
                             }),
                    1u);
  BOOST_REQUIRE_EQUAL(work.pending().size(), 2u);
  BOOST_CHECK_EQUAL(work.pending().front(), 2);
  BOOST_CHECK_EQUAL(work.pending().back(), 1);
  BOOST_CHECK_EQUAL(work.run(2, [](int) {}), 2u);
  BOOST_CHECK(work.converged());
}

BOOST_AUTO_TEST_CASE(lifo_cutoff_and_growth) {
  using Queue = ikos::core::DynamicWorklist< int >;
  Queue q;
  q.schedule(1);
  q.schedule(2);
  q.run(
      1,
      [&](int n) {
        BOOST_CHECK_EQUAL(n, 2);
        BOOST_CHECK(!q.schedule(1));
        q.schedule(3);
      },
      Queue::Order::LIFO);
  BOOST_CHECK(q.pending() == (std::deque< int >{1, 3}));
  q.run(
      1, [](int n) { BOOST_CHECK_EQUAL(n, 3); }, Queue::Order::LIFO);
  BOOST_CHECK_EQUAL(q.pending().front(), 1);
}

BOOST_AUTO_TEST_CASE(frozen_batch_membership) {
  ikos::core::DynamicWorklist< int > q;
  q.schedule(1);
  q.schedule(2);
  BOOST_CHECK_THROW(q.reorder([](const auto&, auto& out) {
    out = {2, 2};
  }),
                    std::logic_error);
  BOOST_CHECK_THROW(q.reorder([&](const auto&, auto&) { q.schedule(3); }),
                    std::logic_error);
  BOOST_CHECK(q.pending() == (std::deque< int >{1, 2}));
  q.reorder([](const auto& keys, auto& out) {
    out.assign(keys.rbegin(), keys.rend());
  });
  std::deque< int > seen;
  q.run(2, [&](int n) {
    seen.push_back(n);
    q.schedule(3);
  });
  BOOST_CHECK(seen == (std::deque< int >{2, 1}));
  BOOST_CHECK(q.pending() == (std::deque< int >{3}));
}

BOOST_AUTO_TEST_CASE(materialized_growth) {
  Iterator it;
  const auto mode = Iterator::Merge::Materialize;
  it.propagate(0, Value(1), mode);
  it.run(1, [](int, const Value&) {});
  it.propagate(0, Value(1), mode);
  BOOST_CHECK(it.converged());
  it.propagate(0, Value(3), mode);
  it.propagate(0, Value(2), mode);
  BOOST_CHECK_EQUAL(it.pending().size(), 1u);
  BOOST_CHECK(it.pre(0).equals(Value(1).join(Value(3))));
  it.run(1, [](int, const Value&) {});
  it.propagate(0, Value::bottom(), mode);
  BOOST_CHECK(it.converged());
}

BOOST_AUTO_TEST_CASE(bounded_external_invariants) {
  using Update = ikos::core::InvariantUpdate;
  using State = std::pair< int, int >;
  std::map< int, State > states;
  auto merge = [](State old, State input) {
    return State(std::max(old.first, input.first), old.second | input.second);
  };
  auto update = [&](int key, State input) {
    return ikos::core::update_invariant(states,
                                        1,
                                        key,
                                        input,
                                        merge,
                                        [](const State& a, const State& b) {
                                          return a.first <= b.first;
                                        });
  };
  BOOST_CHECK(update(2, {1, 1}) == Update::Inserted);
  BOOST_CHECK(update(1, {3, 1}) == Update::Limit);
  BOOST_CHECK(update(3, {3, 1}) == Update::Limit);
  BOOST_CHECK(update(2, {1, 2}) == Update::Stable);
  BOOST_CHECK(states.at(2) == State(1, 3));
  BOOST_CHECK(update(2, {2, 4}) == Update::Grew);
  BOOST_CHECK(states.at(2) == State(2, 7));
  const auto before = states;
  auto fail = [](const State&, const State&) -> bool {
    throw std::logic_error("comparison failed");
  };
  BOOST_CHECK_THROW(ikos::core::update_invariant(states,
                                                 1,
                                                 2,
                                                 State(4, 8),
                                                 merge,
                                                 fail),
                    std::logic_error);
  BOOST_CHECK(states == before);
}

BOOST_AUTO_TEST_CASE(dynamic_batch_budget) {
  ikos::core::DynamicWorklist< int > work;
  work.schedule(1);
  work.schedule(2);
  unsigned orders = 0;
  std::deque< int > seen;
  auto order = [&](const auto& keys, auto& out) {
    ++orders;
    out.assign(keys.rbegin(), keys.rend());
  };
  auto visit = [&](int node) {
    seen.push_back(node);
    if (node <= 2) {
      work.schedule(node + 2);
      work.schedule(5);
    }
  };
  BOOST_CHECK_EQUAL(work.run_batches(0, visit, order), 0u);
  BOOST_CHECK_EQUAL(orders, 0u);
  BOOST_CHECK_EQUAL(work.run_batches(3, visit, order), 3u);
  BOOST_CHECK_EQUAL(orders, 2u);
  BOOST_CHECK(seen == (std::deque< int >{2, 1, 5}));
  BOOST_CHECK(work.pending() == (std::deque< int >{4, 3}));
  BOOST_CHECK_EQUAL(work.run_batches(10, visit, order), 2u);
  BOOST_CHECK(work.converged());
  BOOST_CHECK(seen == (std::deque< int >{2, 1, 5, 4, 3}));
}

BOOST_AUTO_TEST_CASE(dynamic_batch_failure) {
  ikos::core::DynamicWorklist< int > work;
  work.schedule(1);
  work.schedule(2);
  auto order = [](const auto& keys, auto& out) {
    out.assign(keys.begin(), keys.end());
  };
  auto fail = [&](int) {
    BOOST_CHECK_THROW(work.run_batches(
                          0, [](int) {}, order),
                      std::logic_error);
    throw std::runtime_error("visitor failed");
  };
  BOOST_CHECK_THROW(work.run_batches(2, fail, order), std::runtime_error);
  BOOST_CHECK(work.failed());
  BOOST_CHECK(!work.converged());
  BOOST_CHECK_THROW(work.run_batches(
                        1, [](int) {}, order),
                    std::logic_error);
  work.clear();
  work.schedule(3);
  BOOST_CHECK_EQUAL(work.run_batches(
                        1, [](int) {}, order),
                    1u);
  BOOST_CHECK(work.converged());
}
