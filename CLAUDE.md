# bottcher

Series coefficients of the Böttcher map of the Mandelbrot set at infinity, and the area upper bounds
they give, on top of [ray](https://github.com/girving/ray) (the mathematics) and
[series](https://github.com/girving/series) (the power series arithmetic). README.md has the overview.

## Building

- Build with `stamp build`. Do not install elan or run `lake` directly.
- Pins: Lean `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and a ray revision
  built against the same. Change them only as a change of their own.
- Do not pipe `stamp build` into a command that exits early (`head`, `awk '{exit}'`): the build
  hangs. Write the output to a file and filter that.
- Every file is a Lean module. `native_decide` and `#eval` need the code they run as
  `public meta import`, as `Bottcher/Actual.lean` does.

## Layout

- `Bottcher/Pray.lean`: `descent` expresses `pray 2` through `cascade`, `Series.descent` computes it,
  and `pray_newton` solves `p = descent p` by Newton's method. Its `tight` step is an interval Newton
  step using `descent_s`, the slope of `descent` between a point and an enclosure.
  Series square roots and inverses take proofs about their arguments, so `Series.descent` and
  `Series.descent_s` are computed together with their correctness (`DescentGood`, `DescentSGood`)
  from `DescentOk`, `DescentSOk`.
- `Bottcher/Area.lean`: `upper n` bounds the area by Grönwall's formula, `supper n` computes it.
- `Bottcher/Actual.lean`: the bound proved by `native_decide` over exact `Dyadic` arithmetic.

## Numbers to check against

`supper n` is `0.67220183` at `n = 64`, `0.64588195` at `n = 128` and at most `0.63006` at `n = 256`
(exact arithmetic). An `Interval` computation should enclose these.

`stamp build area` builds `AreaBench.lean`, which prints the `Interval` bound at the orders given on
the command line. Measured upper ends of `supper n` (not theorems), with the width of the interval:

| `n` | upper end | width | time |
|---|---|---|---|
| 256 | 0.630058108 | 2.0e-17 | 5 s |
| 1024 | 0.603497425 | 3.6e-15 | 32 s |
| 4096 | 0.583989057 | 2.0e-12 | 150 s |
| 8192 | 0.574924596 | 1.4e-9 | 312 s |
| 16384 | 0.570130288 | 1.7 | 582 s |

Past `n = 8192` the 64 bit endpoints run out of precision: the bound at 16384 is valid but most of
its terms contribute nothing. Going further needs higher precision scalars, not more speed.
