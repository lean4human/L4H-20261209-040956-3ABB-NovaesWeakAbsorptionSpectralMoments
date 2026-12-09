import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory
open scoped BigOperators

/-- The squared Vandermonde of a vector of rates or auxiliary variables. -/
noncomputable def NovaesWeakSpectral.vandermondeSq {M : ℕ} (x : Fin M → ℝ) : ℝ :=
  ∏ i, ∏ j, if i < j then (x i - x j) ^ 2 else 1

/-- Grabsch's unitary-class weight in dwell-time units with rate `γ + x i`
and auxiliary variable `γ * u j`. The common factor from rescaling the
auxiliary variables cancels in normalized moments. At zero this formula
gives the Laguerre weight times an auxiliary factor that also cancels. -/
noncomputable def NovaesWeakSpectral.weight (M : ℕ) (γ : ℝ)
    (p : (Fin M → ℝ) × (Fin M → ℝ)) : ℝ := by
  classical
  exact
    if (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j ∧ p.2 j ≤ 1) then
      Real.exp (-(M : ℝ) * ((∑ i, p.1 i) + γ * (∑ j, p.2 j))) *
        vandermondeSq p.1 * vandermondeSq p.2 *
        ∏ i, ∏ j, (p.1 i + γ * (1 - p.2 j))
    else 0

/-- The normalized mean of the trace of the n-th power of Q. -/
noncomputable def NovaesWeakSpectral.spectralMoment (M n : ℕ) (γ : ℝ) : ℝ :=
  (∫ p : (Fin M → ℝ) × (Fin M → ℝ),
    weight M γ p * ((M : ℝ)⁻¹ * ∑ i, ((γ + p.1 i)⁻¹) ^ n)) /
    (∫ p : (Fin M → ℝ) × (Fin M → ℝ), weight M γ p)

/-- Novaes, arXiv:2305.18235v1, Eq. (40), where both zero-absorption
moments exist. The remainder is for fixed M and n as γ decreases to zero. -/
def wishpool_target_prop : Prop :=
  ∀ M n : ℕ, 1 ≤ n → n < M →
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ < δ →
        |NovaesWeakSpectral.spectralMoment M n γ -
          (NovaesWeakSpectral.spectralMoment M n 0 -
            (n : ℝ) / 2 * NovaesWeakSpectral.spectralMoment M (n + 1) 0 * γ)|
          ≤ C * γ ^ 2
