# Progress log

## Status summary
| Paper item | Lean file | Status |
|---|---|---|
| Obs. 1–3, Eq. (4.2) orientation threshold, coated-sphere remarks | `Closures.lean` | drafted |
| Prop. 1 (sensitivity bound), flat | `SensitivityBound.lean` | drafted |
| Prop. 1, curved sheet (via `s = ln(R/κ)`) | `SensitivityBound.lean` | planned |
| Cor. 1 (finite shape differences) | `SensitivityBound.lean` | drafted |
| Lemma 1 (asymptotic comparison) | `AsymptoticComparison.lean` | drafted |
| Prop. 7 (free-stream sources), flat | `FarField.lean` | drafted |
| Prop. 7, finite κ | `FarField.lean` | planned |
| Prop. 6(a) pressure growth, 6(b) non-existence | `FarField.lean` | planned |
| Obs. 4 (pressure elimination) | — | optional |
| Prop. 2(b),(c), Lemma 2 (growth bound) | — | optional / stretch |
| Props. 2(a), 3, 4, 5, Cor. 2 | — | out of scope (see below) |

## Hypotheses made explicit (implicit in the paper)
- Prop. 1: `c = A₅ Pr > 0`, `A₆ > 0` (physical positivity). The paper's `F' ≥ 0, F' ≢ 0` is
  replaced by the weaker "`F` continuous, nondecreasing, non-constant on `[0,∞)`".
- Solutions are classical: `H` has derivatives `H', H''` (within `[0,∞)`).
- Prop. 7: `D = A₆ + Ra > 0`, `A₅ Pr > 0`; `B ≥ 0` is *not* needed (dropped: more general).
- Lemma 1: only continuity of `c, h₀` and differentiability of `h₀/c` (weaker than `C¹`).

## Out of scope and why
- Prop. 2(a), 3, 5(1), Cor. 2 use Kummer / Hermite functions of non-integer order, which are not
  in Mathlib; their asymptotics would have to be developed from scratch.
- Prop. 4 needs spectral theory of Schrödinger operators on a half-line (discreteness, simplicity),
  not available in Mathlib.

## Environment notes
- Native Windows, elan 4.4.0, Lean v4.36.0, Mathlib v4.36.0 (cache: 9117 files).
- The machine has 7.7 GB RAM; `import Mathlib` is slow when other Lean builds run concurrently.
  Files therefore use targeted imports.

## Log
- 2026-11-25: environment set up; branch `lean-formalization`; files drafted.
