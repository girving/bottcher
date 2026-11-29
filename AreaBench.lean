module

import Bottcher.Area
import Series.Series.Interval
import Interval.Interval.Pi

/-!
# Compute the `Interval` area bound at the orders given on the command line

`stamp build area`, then `.lake/stamp/bin/area 1024 2048` (with the toolchain's `lean` on `PATH`).
This prints the upper end of `supper n` (the bound divided by `π`), its width, the bound itself and
the time taken. The results are measurements, not theorems: see `Bottcher/Actual.lean` for the bound
that is proved.
-/

public def main (args : List String) : IO Unit := do
  for a in args do
    let n := a.toNat!
    let t0 ← IO.monoMsNow
    let s : Interval := supper n
    let hi := s.hi.toFloat
    let t1 ← IO.monoMsNow
    let area : Interval := 0 ∪ .pi * s
    IO.println s!"n={n}: area/pi hi {hi * 1e9} e-9, width {s.size.toFloat * 1e18} e-18, area hi {area.hi.toFloat * 1e9} e-9 ({t1 - t0} ms)"
    (← IO.getStdout).flush
