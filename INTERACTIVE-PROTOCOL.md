# Interactive protocol experiment

Two independent randomized-response initializations produce hidden cached
bits. Each query routes to one mechanism, reads its cached bit and toggles
its state. Arbitrary finite deterministic adaptive analysts choose routes
from the entire public transcript. Randomized analysts can be treated by
conditioning on independent analyst randomness, but are not formalized here.
A pointwise bind bound composes the initialization privacy bounds, and
deterministic transcript postprocessing spends no additional budget. The
product bound is 3 when at most one input bit changes, and 9 in general.

This deliberately restricted protocol tests transcript reasoning with
correlated replies and interleaving. It does NOT prove general concurrent
composition for arbitrary interactive mechanisms or implement native mutable
session handles. State is a pure pair, not an externally accessible object.
The intended next comparison is a stateful query kernel with fresh per-query
randomness and a public ledger, before deciding on a generic protocol API.

A second experiment models state updates deterministically from private
state, query, and public reply, with fresh sampling at every step. A generic
relational state invariant and local answer bound yield a transcript bound
m^n for arbitrary finite adaptive analysts. The example routes fresh
randomized response between two bits and updates the selected bit based
on its answer. This is still not a theorem for arbitrary correlated hidden
random states, nor a native session manager or per-mechanism budget ledger.
