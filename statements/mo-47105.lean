import Mathlib

/-!
# Fixed points of nonexpansive set-valued maps with closed values in ℓ²

Source: https://mathoverflow.net/questions/47105
Credit: @IndigoDosSantos

The question: let `C` be a nonempty bounded closed convex subset (say, the unit ball) of
`ℓ²(ℕ)`, and let `T : C → 2^C` be a map such that `T x` is nonempty and closed for each `x`,
and `D(T x, T y) ≤ ‖x - y‖` for all `x, y ∈ C`, where `D` is the Hausdorff metric
`D(A, B) = inf {r > 0 : N_r(A) ⊇ B, N_r(B) ⊇ A}` and `N_r(S) = {x ∈ C : d(x, S) < r}` is the
`r`-neighborhood of `S`. Does `T` have a fixed point, i.e. a point `x ∈ C` with `x ∈ T x`?

`main` states that the answer is yes. The question recalls that the answer is yes when `T` is a
contraction or when every `T x` is compact; neither is assumed here.

Conventions and reading choices.
* `ℓ²(ℕ)` is the real Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`. Complex scalars would give the same
  question: as a real normed space, `ℓ²(ℕ, ℂ)` is isometric to `ℓ²(ℕ, ℝ)` (interleave real and
  imaginary parts), and the hypotheses and the conclusion only use the real affine structure and
  the norm.
* `C` ranges over all nonempty bounded closed convex subsets, as in the first sentence; the unit
  ball is the example the question names.
* `T` is a function on the whole space; only its values at points of `C` are used, and they are
  subsets of `C`.
* `d(x, S)` is `Metric.infDist x S`, and `D` is defined word for word as in the question (an
  infimum of reals; the set is nonempty because `C` is bounded).
-/

namespace OMA.S_mo_47105

/-- The real Hilbert space `ℓ²(ℕ)`. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- `N_r(S) = {x ∈ C : d(x, S) < r}`, the `r`-neighborhood of `S` in `C`. -/
def nbhd (C S : Set L2) (r : ℝ) : Set L2 :=
  {x | x ∈ C ∧ Metric.infDist x S < r}

/-- The Hausdorff metric of the question: `D(A, B) = inf {r > 0 : N_r(A) ⊇ B, N_r(B) ⊇ A}`. -/
noncomputable def hausdorffD (C A B : Set L2) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ B ⊆ nbhd C A r ∧ A ⊆ nbhd C B r}

theorem main : ∀ C : Set L2, C.Nonempty → Bornology.IsBounded C → IsClosed C → Convex ℝ C →
    ∀ T : L2 → Set L2,
      (∀ x ∈ C, (T x).Nonempty ∧ IsClosed (T x) ∧ T x ⊆ C) →
      (∀ x ∈ C, ∀ y ∈ C, hausdorffD C (T x) (T y) ≤ ‖x - y‖) →
      ∃ x ∈ C, x ∈ T x := by
  sorry

end OMA.S_mo_47105
