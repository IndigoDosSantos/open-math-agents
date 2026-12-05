import Mathlib

/-!
# Sudakov's minoration

Source: https://mathoverflow.net/questions/485785
Credit: @IndigoDosSantos

The question asks for a short or elementary proof of Sudakov's minoration, which it states as
follows: if `X₁, …, Xₙ` are jointly Gaussian random variables that are centered and satisfy
`𝔼[(Xᵢ - Xⱼ)²] ≥ a²` for all `i ≠ j` and some `a > 0`, then
`𝔼[max_{1 ≤ i ≤ n} Xᵢ] ≥ C a √(log n)` for some universal constant `C > 0`.
`main` is this inequality, the only precise claim of the question.

Conventions and reading choices.
* The universal constant comes first: one `C > 0` works for every `n`, every probability space,
  every such family and every `a`.
* `X₁, …, Xₙ` is a family `X : Fin n → Ω → ℝ` of random variables on a probability space
  `(Ω, P)`. Jointly Gaussian means that the random vector `ω ↦ (X₁ ω, …, Xₙ ω)` has a Gaussian
  law: Mathlib's `HasGaussianLaw`, i.e. the image of the law under every continuous linear form
  on `ℝⁿ` is a real Gaussian measure (degenerate ones, of variance `0`, included).
* Centered means `𝔼[Xᵢ] = 0` for every `i`.
* `log` is the natural logarithm, and `max_{1 ≤ i ≤ n} Xᵢ` is `⨆ i, X i ω`. For `n ≤ 1` the right
  side `C a √(log n)` is `0`, and for `n = 0` both sides are `0`.
-/

namespace OMA.S_mo_485785

open MeasureTheory ProbabilityTheory

theorem main : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin n → Ω → ℝ) (a : ℝ),
      HasGaussianLaw (fun ω i ↦ X i ω) P →
      (∀ i, ∫ ω, X i ω ∂P = 0) →
      0 < a →
      (∀ i j, i ≠ j → a ^ 2 ≤ ∫ ω, (X i ω - X j ω) ^ 2 ∂P) →
      C * a * Real.sqrt (Real.log n) ≤ ∫ ω, (⨆ i, X i ω) ∂P := by
  sorry

end OMA.S_mo_485785
