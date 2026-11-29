import Mathlib

/-!
# What is the smallest Skewes's number?

Source: https://en.wikipedia.org/wiki/Skewes's_number
Credit: @mwhuss

Wikipedia: "Skewes's number is the smallest natural number x for which the prime-counting
function π(x) exceeds the logarithmic integral function li(x)."

Reading decisions (matching the desk's accepted formalization of this same page,
FormalConjectures/Wikipedia/SkewesNumber.lean, `theorem skewes_number`):
- the domain is integers `n ≥ 2`: this avoids the singularity of `li` at 1 and the trivial
  `0 = π(0) = li(0)`;
- `π` is Mathlib's `Nat.primeCounting`, cast to `ℝ`;
- `li` is the Cauchy principal-value logarithmic integral
  `li(x) = li(2) + ∫₂^x dt / log t`, with
  `li(2) = ∫_(0,1) (1 / log(1+u) + 1 / log(1-u)) du ≈ 1.04516378`,
  inlined from FormalConjecturesForMathlib/Analysis/SpecialFunctions/LogIntegral.lean
  because Mathlib v4.33.1 has no `Real.logIntegral`;
- the source asks for a value, so `answer` is the `sInf` of the crossing set and `main`
  asserts it is the LEAST element of the set: the least crossing is attained and bounds
  the whole family.
-/

namespace OMA.S_wp_what_is_the_smallest_skewes_s_number

/-- Cauchy principal value
`li(2) = ∫ u in (0, 1), (1 / log(1 + u) + 1 / log(1 - u)) ≈ 1.04516378`. -/
noncomputable def liTwo : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u))

/-- Principal-value logarithmic integral `li(x) = li(2) + ∫₂^x dt / log t`. -/
noncomputable def li (x : ℝ) : ℝ :=
  liTwo + ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- The set of integers `n ≥ 2` where the prime-counting function overtakes the
logarithmic integral: `π(n) > li(n)`. -/
def crossings : Set ℕ :=
  { n | 2 ≤ n ∧ li (n : ℝ) < (Nat.primeCounting n : ℝ) }

/-- The smallest Skewes's number: the least integer `n ≥ 2` with `π(n) > li(n)`. -/
noncomputable def answer : ℕ := sInf crossings

/-- What is the smallest Skewes's number? It is the least integer `n ≥ 2` satisfying
`π(n) > li(n)`: `answer` belongs to the crossing set and is a lower bound for it, and by the
source's unconditional bounds (no crossover below `10^19`, Büthe 2015; a crossing below
`e^727.9513468`, Saouter–Demichel 2010) it lies in `[10^19, exp 727.9513468)`. -/
theorem main :
    IsLeast crossings answer
      ∧ (10 ^ 19 : ℝ) ≤ (answer : ℝ) ∧ (answer : ℝ) < Real.exp 727.9513468 := by
  sorry

end OMA.S_wp_what_is_the_smallest_skewes_s_number
