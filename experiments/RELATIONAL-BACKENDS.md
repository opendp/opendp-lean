# Relational backend experiment

The row-local plan is interpreted once in Lean, and the ordinary verified
transformation and aggregate constructors establish its stability. The
experimental adapter consumes the same syntax, serialized from Lean. It
does not infer a second stability map.

The initial physical contract is non-null signed 64-bit integer columns
with a public bound on the number of input rows. All supported scalar
operators preserve representability when their literals and clipping
endpoints are representable. Projections are nonempty; row-local plans
cannot increase cardinality. The certified aggregate term bound times
the public row cap must fit the positive signed 64-bit range. The
partial-accumulation theorem bounds every subbag, including the complete
aggregate. No observed private row count is used to admit a query.

Polars literal projections are broadcast using with_columns before
selecting the new columns. SQL explicitly casts integer literals, and both
engines use zero on empty sums. Count is a sum of ones. These translations
assume that the engine implements the stated primitive and aggregate
semantics, including preservation of row multiplicities. The conformance
test compares both engines to the executable Lean interpretation; it is
not a proof of the engines.

The current experiment binds synthetic input directly and returns raw
aggregates solely for conformance tests. It is not a public private-query
API. The next integration must bind external inputs under a trusted
domain/snapshot contract, keep aggregates inside the execution boundary,
and invoke a native verified mechanism. Neither a private-data-dependent
error nor a repeatable lazy randomized handle is a private release.
