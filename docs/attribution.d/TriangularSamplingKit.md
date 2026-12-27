# TriangularSamplingKit

Original Lean formalization and example by @dhw1225, contributed under Apache-2.0. Written with OpenAI GPT-6 in Codex. The module imports only Mathlib.

## Result

Choose a coordinate and its value uniformly on the grid of integer triples with nonnegative entries summing to `n`. Try a uniform point on that slice. After a failure, draw again on the same slice, mixing its uniform law with uniform draws near either endpoint. The draws are independent conditional on the slice.

If the first success probability is `m`, the chance of at least one success is at least `m + m * (1 - m)^2 / 64`. This holds even for the one-point grid. A fixed direction attains at least this bound when averaged over the slice value. The proof controls failures on a square of low coordinate values and uses the endpoint draws to cover points with a large remaining coordinate.

The example applies the estimate to a target whose first-trial mass is at least one half. It bounds the target size below by `(n + 1)^2 / 8` and proves that one direction has success probability at least `257 / 512`.
