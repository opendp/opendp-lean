\name{Context}
\alias{Context}
\alias{Query}
\alias{context_compositor}
\alias{compositor}
\alias{domain_of}
\alias{metric_of}
\alias{space_of}
\alias{auto}
\alias{resolve}
\alias{param}
\alias{release}
\alias{current_privacy_loss}
\alias{remaining_privacy_loss}
\title{Build and release queries in a privacy context}
\description{Bind data to a native sequential compositor or privacy filter and build queries under its privacy budget.}
\usage{
context_compositor(data, privacy_unit, privacy_loss,
  split_evenly_over = NULL, split_by_weights = NULL, domain = NULL)
domain_of(.T, infer = FALSE)
metric_of(.M)
space_of(.T, .M = NULL, infer = FALSE)
Query(chain, output_measure, d_in = NULL, d_out = NULL, context = NULL)
compositor(x, split_evenly_over = NULL, split_by_weights = NULL,
  d_out = NULL, output_measure = NULL, alpha = NULL)
auto()
resolve(x, allow_transformations = FALSE, bounds = NULL, .T = NULL)
param(x, allow_transformations = FALSE, bounds = NULL, .T = NULL)
release(x, data = NULL, bounds = NULL, .T = NULL)
current_privacy_loss(x)
remaining_privacy_loss(x)
}
\arguments{
\item{data}{Private data. For \code{release}, omit data for a context-bound query and supply it for a stand-alone query.}
\item{privacy_unit}{A metric and input distance from \code{unit_of}.}
\item{privacy_loss}{A privacy budget from \code{loss_of}.}
\item{split_evenly_over}{Positive number of fixed query allocations. If neither split is supplied, use a privacy filter.}
\item{split_by_weights}{Nonnegative public weights, at least one positive; mutually exclusive with \code{split_evenly_over}.}
\item{domain}{Explicit public input domain.}
\item{x}{A context for accounting accessors, or a query for the other functions.}
\item{allow_transformations}{Whether to return an unfinished transformation.}
\item{bounds}{Optional public search bounds for an \code{auto()} parameter.}
\item{.T}{Search type (\code{"float"} or \code{"int"}) for query calibration, or a supported carrier type or public example for domain construction.}
\item{.M}{Metric descriptor or supported metric name.}
\item{infer}{Infer a carrier from a public example. Inferring from sensitive data may violate privacy.}
\item{chain}{A space, transformation or measurement for a stand-alone query.}
\item{d_in}{Optional input distance for calibration.}
\item{context}{Optional context to which the query is bound.}
\item{d_out}{Optional finite privacy budget for a query or nested compositor.}
\item{output_measure}{For \code{Query}, \code{"approx_dp"} or \code{"zCDP"}; for a nested compositor, optionally the matching parent measure. Cross-measure conversion is not supported.}
\item{alpha}{Reserved for measure conversion, which is not supported.}
}
\details{
Use \code{Context$compositor(...)} or \code{context_compositor(...)} to create a context.
\code{query(context)} starts a query, and \code{chain} appends a transformation or measurement.
Use \code{auto()} for one constructor parameter to calibrate it against the allocation.
\code{resolve} and \code{param} use only public relation checks and do not access the data.
\code{release} reserves an allocation and executes the measurement.
An allocation is not refunded on an execution error, because private data may already have been accessed;
accounting accessors can therefore conservatively overstate consumption after a rejected execution.
Without a split, the context uses a native privacy filter. Supply a per-query allowance to \code{query}, for example \code{query(ctx, epsilon = 0.5)}, when using \code{auto()}. Filter accounting accessors report realized loss and a conservative remaining budget.
Use \code{loss_of(epsilon = Inf)} for an unbounded odometer; it reports realized loss but has no remaining budget. A nested \code{compositor(query(ctx), ...)} reserves its full declared cap in the parent when released. Child queries can then run independently.
Domain inference assumes the input type and structure are public; supply an explicit domain otherwise. Polars is not exposed by this adapter.
}
\examples{
ctx <- Context$compositor(1, unit_of(absolute = 1L), loss_of(epsilon = 0.5),
  domain = int_domain("i16", c(-5, 5)), split_evenly_over = 1)
q <- chain(query(ctx), then_laplace(auto()))
param(q, bounds = c(1, 4))
release(q, bounds = c(1, 4))
}
