\name{opendplean}
\alias{opendplean}
\alias{int_domain}
\alias{float_domain}
\alias{bool_domain}
\alias{atom_domain}
\alias{vector_domain}
\alias{map_domain}
\alias{absolute_distance}
\alias{directional_distance}
\alias{length_distance}
\alias{symmetric_distance}
\alias{discrete_distance}
\alias{l1_distance}
\alias{l2_distance}
\alias{linf_distance}
\alias{l01inf_distance}
\alias{l02inf_distance}
\alias{make_space}
\alias{space_equal}
\alias{space_domain}
\alias{space_metric}
\alias{member}
\alias{domain_bounds}
\alias{input_space}
\alias{output_space}
\alias{input_domain}
\alias{input_metric}
\alias{output_domain}
\alias{output_metric}
\alias{invoke}
\alias{map}
\alias{check}
\alias{chain}
\alias{make_chain_tt}
\alias{make_chain_mt}
\alias{postprocess}
\alias{make_chain_pm}
\alias{make_composition}
\alias{pair}
\alias{make_poisson}
\alias{make_select_private_candidate_best}
\alias{make_select_private_candidate_at_least}
\alias{privacy_budget}
\alias{allows}
\alias{allows_zcdp}
\alias{delta}
\alias{log_delta}
\alias{epsilon}
\alias{epsilon_from_log_delta}
\alias{beta}
\alias{enable_features}
\alias{disable_features}
\alias{assert_features}
\alias{privacy_guarantee}
\alias{with_approx_dp}
\alias{with_zCDP}
\alias{privacy_accountant}
\alias{accountant_add}
\alias{accountant_guarantee}
\alias{query}
\alias{make_adaptive_composition}
\alias{make_fully_adaptive_composition}
\alias{make_privacy_filter}
\alias{privacy_loss}
\alias{pure_dp}
\alias{approx_dp}
\alias{zcdp}
\alias{approx_zcdp}
\alias{renyi_dp}
\alias{approx_renyi_dp}
\alias{fits}
\alias{make_user_transformation}
\alias{make_user_measurement}
\alias{with_renyiDP}
\alias{with_log_profile}
\alias{domain_carrier_type}
\alias{domain_nan}
\alias{metric_type}
\alias{to_then}
\alias{then_postprocess}
\alias{binary_search}
\alias{binary_search_param}
\alias{binary_search_chain}
\alias{laplacian_scale_to_accuracy}
\alias{accuracy_to_laplacian_scale}
\alias{gaussian_scale_to_accuracy}
\alias{accuracy_to_gaussian_scale}
\alias{discrete_laplacian_scale_to_accuracy}
\alias{accuracy_to_discrete_laplacian_scale}
\alias{i8}
\alias{i16}
\alias{i32}
\alias{i64}
\alias{u8}
\alias{u16}
\alias{u32}
\alias{u64}
\alias{f32}
\alias{f64}
\alias{bool}
\alias{infer_atom_type}
\alias{ExtrinsicObject}
\alias{UserQueryable}
\alias{new_queryable}
\alias{user_domain}
\alias{user_distance}
\alias{domain_descriptor}
\alias{metric_descriptor}
\alias{discrete_gaussian_scale_to_accuracy}
\alias{accuracy_to_discrete_gaussian_scale}
\alias{new_hashtab}
\alias{as_hashtab}
\title{OpenDP Lean framework}
\description{
  Native interfaces for constructing domains, metrics, transformations,
  measurements, and privacy accountants. Compatibility and privacy maps
  are implemented by the Lean library.
}
\details{
  Use \code{make_space()} to combine a domain and metric, and
  \code{chain()} to compose a transformation with a transformation or
  measurement. \code{invoke()} executes a computation;
  \code{map()} returns its stability or privacy map, and
  \code{check()} tests a proposed bound.

  Computations also accept the OpenDP R calling convention:
  \code{m(arg = data)}, \code{m(d_in = distance)}, and
  \code{m(d_in = distance, d_out = budget)}.
  \code{to_then(make_laplace)} creates a constructor for the native R pipe.
  \code{binary_search_param()} and \code{binary_search_chain()} calibrate
  public constructor parameters using only certified checks.
  Integer search supports R's non-missing integer range; float search uses
  binary64. Supply explicit bounds for predicates with a restricted domain.

  Type constants such as \code{i32} and \code{f64} are native dtype names.
  \code{infer_atom_type()} infers a supported atomic dtype from a public example.
  The scale/accuracy functions estimate ideal additive noise tolerances,
  not privacy certificates or floating-point release rounding error.
  Discrete Laplace tolerances can be floored, and their inverse searches
  for the largest scale satisfying the real-valued tolerance.
  Discrete Gaussian accuracy uses the strict integer tail threshold
  (probability of absolute noise greater than or equal to the threshold).
  At scales above 1024 it uses a conservative integral estimate rather
  than summing individual masses. These are numerical estimates, not
  formally certified rounding bounds.

  Integer inputs may be unclassed numeric vectors in the safe integer
  range or decimal strings representing exact 64-bit values. A release
  containing a wider integer is returned as a character vector.
  Binary32 inputs must be exactly representable. Missing values are
  rejected. Map inputs may be lists of key/value pairs or R hash tables
  created by \code{new_hashtab()}. Map releases remain pair lists;
  \code{as_hashtab()} converts them to R hash tables. Selection indices
  are zero-based.

  Private candidate selection accepts a scored pair, returning the best or
  first passing candidate, or NULL. The mean bounds the expected number of
  independent repetitions. Intermediate candidates, timing and failures
  are not included in the privacy guarantee.

  Privacy guarantees describe bounds for fixed laws. Odometer loss is
  realized accounting information, not a guarantee for the transcript.
  \code{ExtrinsicObject} permits an arbitrary R release from a trusted
  measurement. The native owner preserves the object until its last
  reference is dropped. Objects are interpreter-local and are not serialized.
  The asserted privacy contract covers all observable release behavior,
  including any mutable or callable objects returned.
  \code{new_queryable(transition)} accepts a trusted function of a query
  and an internal-query flag (always false for the public interface).
  Use \code{TO = UserQueryable} for a trusted interactive measurement.
  Its asserted map must bound the entire adaptive transcript, including
  failures. For foreign interactive measurements, native accounting
  retains only zero-slack DP, zCDP and RDP certificates. Ordinary
  composition combines the retained bounds, and capped and uncapped
  odometers account for the child bound at creation.
  User-defined domains use a pure membership predicate and user-defined
  distances use a pure adjacency-weakening comparator (default: \code{<=}).
  These are trusted contracts, not verified relations. Reuse the same
  descriptor to compose computations; equal display identifiers alone do
  not establish compatibility. User distances accept arbitrary host objects.
  A custom domain may also use a standard distance representation, but
  the caller must establish its adjacency semantics; native numerical
  mechanisms still require a registered numerical domain.
  Membership callback failure rejects the input. User computations and
  asserted privacy bounds require an explicit
  \code{enable_features("honest-but-curious")} opt-in and independently
  established mathematical contracts. Do not create reference cycles
  through a callback capturing its own native measurement.
}
\examples{
d <- int_domain("i32", bounds = c(-10, 10))
s <- make_space(d, absolute_distance())
m <- chain(make_identity(s), then_laplace(scale = 2))
check(m, 1, privacy_budget(approx_dp = c(1, 0)))
invoke(m, 4)
}
