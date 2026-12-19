import Mathlib
import Target

open MeasureTheory

private noncomputable def l4h_e4 : (Fin 2 → ℝ) × (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ))

private lemma l4h_mp_e4 : MeasurePreserving l4h_e4 volume volume :=
  (volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)

private def l4h_D4 : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

private def l4h_D4_open : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

private def l4h_S_log : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 3) ×ˢ
    (Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 2) ×ˢ Set.Icc ((3 : ℝ) / 4) 1)

private def l4h_S_pos : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Set.Icc ((1 : ℝ) / 2) 1 ×ˢ Set.Icc (2 : ℝ) 3) ×ˢ
    (Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 2) ×ˢ Set.Icc ((3 : ℝ) / 4) 1)

private noncomputable def l4h_pref (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.exp (-2 * (q.1.1 + q.1.2)) * (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2

private noncomputable def l4h_dom4 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.exp (-q.1.1) * Real.exp (-q.1.2)

private noncomputable def l4h_prodW (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) *
    ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)))

private noncomputable def l4h_prodP (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (2 : ℝ)⁻¹ *
    ((q.1.1 + γ * (1 - q.2.1 - q.2.2)) *
        ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) +
      (q.1.2 + γ * (1 - q.2.1 - q.2.2)) *
        ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))))

private noncomputable def l4h_weight4 (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * l4h_prodW γ q

private noncomputable def l4h_pInt4 (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * l4h_prodP γ q

private noncomputable def l4h_lInt4 (γ : ℝ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹ *
    (((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
      ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹)

private lemma l4h_measurableSet_D4 : MeasurableSet l4h_D4 :=
  (measurableSet_Ici.prod measurableSet_Ici).prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma l4h_measurableSet_D4_open : MeasurableSet l4h_D4_open :=
  (measurableSet_Ioi.prod measurableSet_Ioi).prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma l4h_measurableSet_S_log : MeasurableSet l4h_S_log :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma l4h_measurableSet_S_pos : MeasurableSet l4h_S_pos :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)

private lemma l4h_S_log_subset_D4 : l4h_S_log ⊆ l4h_D4 := by
  intro q hq
  simp only [l4h_S_log, l4h_D4, Set.mem_prod, Set.mem_Ici, Set.mem_Icc] at hq ⊢
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ := hq
  exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

private lemma l4h_S_pos_subset_D4 : l4h_S_pos ⊆ l4h_D4 := by
  intro q hq
  simp only [l4h_S_pos, l4h_D4, Set.mem_prod, Set.mem_Ici, Set.mem_Icc] at hq ⊢
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩ := hq
  exact ⟨⟨by linarith, by linarith⟩, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

private lemma l4h_D4_open_ae_eq : (l4h_D4_open : Set ((ℝ × ℝ) × (ℝ × ℝ))) =ᵐ[volume] l4h_D4 := by
  have h1 : (Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.Ici (0 : ℝ) := Ioi_ae_eq_Ici
  have h2 : (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) : Set (ℝ × ℝ)) =ᵐ[volume]
      (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :=
    Measure.set_prod_ae_eq h1 h1
  exact Measure.set_prod_ae_eq h2 Filter.EventuallyEq.rfl

private lemma l4h_integrableOn_mul_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → ℝ} {g : β → ℝ} {s : Set α} {t : Set β}
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g t ν) :
    IntegrableOn (fun p : α × β => f p.1 * g p.2) (s ×ˢ t) (μ.prod ν) := by
  unfold IntegrableOn at hf hg ⊢
  rw [← Measure.prod_restrict]
  exact hf.mul_prod hg

private lemma l4h_vandermondeSq_two (x : Fin 2 → ℝ) :
    NovaesWeakSpectral.vandermondeSq x = (x 0 - x 1) ^ 2 := by
  unfold NovaesWeakSpectral.vandermondeSq
  rw [Fin.prod_univ_two]
  simp [Fin.prod_univ_two]

private lemma l4h_e4_val (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    l4h_e4 p = ((p.1 0, p.1 1), (p.2 0, p.2 1)) := rfl

private lemma l4h_weight_eq_indicator (γ : ℝ) (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    NovaesWeakSpectral.weight 2 γ p = l4h_D4.indicator (l4h_weight4 γ) (l4h_e4 p) := by
  unfold NovaesWeakSpectral.weight
  have hcond :
      ((∀ i : Fin 2, 0 ≤ p.1 i) ∧ (∀ j : Fin 2, 0 ≤ p.2 j ∧ p.2 j ≤ 1)) ↔
        l4h_e4 p ∈ l4h_D4 := by
    rw [l4h_e4_val]
    simp only [l4h_D4, Set.mem_prod, Set.mem_Ici, Set.mem_Icc, Fin.forall_fin_two]
  by_cases hp : l4h_e4 p ∈ l4h_D4
  · rw [Set.indicator_of_mem hp, ite_eq_left (hcond.mpr hp)]
    rw [l4h_vandermondeSq_two, l4h_vandermondeSq_two, l4h_e4_val]
    unfold l4h_weight4 l4h_pref l4h_prodW
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, Nat.cast_ofNat]
    have hexp :
        Real.exp (-2 * (p.1 0 + p.1 1 + γ * (p.2 0 + p.2 1))) =
          Real.exp (-2 * (p.1 0 + p.1 1)) * Real.exp (-2 * γ * (p.2 0 + p.2 1)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    ring
  · rw [Set.indicator_of_notMem hp, ite_eq_right (fun h => hp (hcond.mp h))]

private lemma l4h_Z_eq (γ : ℝ) :
    (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), NovaesWeakSpectral.weight 2 γ p) =
      ∫ q in l4h_D4, l4h_weight4 γ q := by
  have h1 :
      (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), NovaesWeakSpectral.weight 2 γ p) =
        ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), l4h_D4.indicator (l4h_weight4 γ) (l4h_e4 p) := by
    congr 1; funext p; exact l4h_weight_eq_indicator γ p
  rw [h1, l4h_mp_e4.integral_comp' (l4h_D4.indicator (l4h_weight4 γ)),
    integral_indicator l4h_measurableSet_D4]

private lemma l4h_N1_eq (γ : ℝ) :
    (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      NovaesWeakSpectral.weight 2 γ p * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ((γ + p.1 i)⁻¹) ^ 1)) =
      ∫ q in l4h_D4, l4h_weight4 γ q * ((2 : ℝ)⁻¹ * ((γ + q.1.1)⁻¹ + (γ + q.1.2)⁻¹)) := by
  have h1 :
      (∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
        NovaesWeakSpectral.weight 2 γ p * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, ((γ + p.1 i)⁻¹) ^ 1)) =
        ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ),
          l4h_D4.indicator
            (fun q => l4h_weight4 γ q * ((2 : ℝ)⁻¹ * ((γ + q.1.1)⁻¹ + (γ + q.1.2)⁻¹)))
            (l4h_e4 p) := by
    congr 1; funext p
    rw [l4h_weight_eq_indicator γ p]
    by_cases hp : l4h_e4 p ∈ l4h_D4
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, l4h_e4_val]
      simp only [Fin.sum_univ_two, pow_one]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, zero_mul]
  rw [h1, l4h_mp_e4.integral_comp', integral_indicator l4h_measurableSet_D4]

private lemma l4h_poly_div (γ x u0 u1 : ℝ) (hpos : γ + x ≠ 0) :
    ((x + γ * (1 - u0)) * (x + γ * (1 - u1))) * (γ + x)⁻¹ =
      (x + γ * (1 - u0 - u1)) + γ ^ 2 * (u0 * u1) * (γ + x)⁻¹ := by
  field_simp [hpos]
  ring

private lemma l4h_N1_integrand_eq (γ : ℝ) (hγ : 0 < γ) (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ l4h_D4) :
    l4h_weight4 γ q * ((2 : ℝ)⁻¹ * ((γ + q.1.1)⁻¹ + (γ + q.1.2)⁻¹)) =
      l4h_pInt4 γ q + γ ^ 2 * l4h_lInt4 γ q := by
  have hx0_nn : 0 ≤ q.1.1 := hq.1.1
  have hx1_nn : 0 ≤ q.1.2 := hq.1.2
  have hx0 : γ + q.1.1 ≠ 0 := by linarith
  have hx1 : γ + q.1.2 ≠ 0 := by linarith
  have h0 := l4h_poly_div γ q.1.1 q.2.1 q.2.2 hx0
  have h1 := l4h_poly_div γ q.1.2 q.2.1 q.2.2 hx1
  unfold l4h_weight4 l4h_pInt4 l4h_lInt4 l4h_prodW l4h_prodP
  calc
    l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) *
        (((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) *
          ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)))) *
        ((2 : ℝ)⁻¹ * ((γ + q.1.1)⁻¹ + (γ + q.1.2)⁻¹))
      = l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (2 : ℝ)⁻¹ *
          ((((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹) *
              ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) +
            (((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹) *
              ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2)))) := by ring
    _ = l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (2 : ℝ)⁻¹ *
          (((q.1.1 + γ * (1 - q.2.1 - q.2.2)) + γ ^ 2 * (q.2.1 * q.2.2) * (γ + q.1.1)⁻¹) *
              ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) +
            ((q.1.2 + γ * (1 - q.2.1 - q.2.2)) + γ ^ 2 * (q.2.1 * q.2.2) * (γ + q.1.2)⁻¹) *
              ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2)))) := by rw [h0, h1]
    _ = _ := by ring

private lemma l4h_N1_zero_eq_P0 :
    (∫ q in l4h_D4, l4h_weight4 0 q * ((2 : ℝ)⁻¹ * ((0 + q.1.1)⁻¹ + (0 + q.1.2)⁻¹))) =
      ∫ q in l4h_D4, l4h_pInt4 0 q := by
  rw [← setIntegral_congr_set l4h_D4_open_ae_eq, ← setIntegral_congr_set l4h_D4_open_ae_eq]
  refine setIntegral_congr_fun l4h_measurableSet_D4_open ?_
  intro q hq
  have hx0 : q.1.1 ≠ 0 := ne_of_gt hq.1.1
  have hx1 : q.1.2 ≠ 0 := ne_of_gt hq.1.2
  unfold l4h_weight4 l4h_pInt4 l4h_prodW l4h_prodP
  simp only [zero_mul, add_zero, zero_add]
  field_simp [hx0, hx1]

private lemma l4h_exp_neg_approx (t : ℝ) (ht : 0 ≤ t) :
    |Real.exp (-t) - (1 - t)| ≤ t ^ 2 / 2 := by
  have hlow : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t)
    linarith
  have hhigh : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
    let g : ℝ → ℝ := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x)
    have hderiv : ∀ x, HasDerivAt g (-1 + x + Real.exp (-x)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (-1 + x) x := by
        have ha : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x := by
          have h__ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (zero_sub 1)
          exact h__.congr_of_eventuallyEq (f₁ := fun y : ℝ => (1 : ℝ) - y)
            (Filter.Eventually.of_forall fun y => (Pi.sub_apply (fun _ : ℝ => (1 : ℝ)) id y).symm)
        have hb : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
          convert this using 1
          ring
        exact ha.add hb
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
        refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
        · simp [Function.comp]
        
        ring
      have h3 := h1.sub h2
      convert h3 using 1
      ring
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact continuousOn_of_forall_continuousAt (fun x _ => (hderiv x).differentiableAt.continuousAt)
      · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
      · intro x _
        rw [(hderiv x).deriv]
        have := Real.add_one_le_exp (-x)
        linarith
    have h0 : g 0 ≤ g t := hmono Set.self_mem_Ici ht ht
    have hg0 : g 0 = 0 := by simp [g]
    have : 0 ≤ 1 - t + t ^ 2 / 2 - Real.exp (-t) := by simpa [g, hg0] using h0
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma l4h_one_add_pow4_exp (x : ℝ) (hx : 0 ≤ x) :
    (1 + x) ^ 4 * Real.exp (-2 * x) ≤ 65 * Real.exp (-x) := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hx1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hx2 : x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx 2
  have hx3 : x ^ 3 / 6 ≤ Real.exp x := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx 3
  have hx4 : x ^ 4 / 24 ≤ Real.exp x := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp x hx 4
  have hpoly : (1 + x) ^ 4 ≤ 65 * Real.exp x := by
    have : (1 + x) ^ 4 = 1 + 4 * x + 6 * x ^ 2 + 4 * x ^ 3 + x ^ 4 := by ring
    linarith
  have hpos : 0 < Real.exp (-2 * x) := Real.exp_pos _
  have hexp : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]; ring_nf
  calc
    (1 + x) ^ 4 * Real.exp (-2 * x) ≤ (65 * Real.exp x) * Real.exp (-2 * x) :=
      mul_le_mul_of_nonneg_right hpoly (le_of_lt hpos)
    _ = 65 * (Real.exp x * Real.exp (-2 * x)) := by ring
    _ = 65 * Real.exp (-x) := by rw [hexp]

private lemma l4h_integrableOn_exp_neg_Ici :
    IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ici 0) volume := by
  have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) volume := by
    simpa [neg_one_mul] using h
  exact (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp h1

private lemma l4h_integrableOn_dom4 : IntegrableOn l4h_dom4 l4h_D4 volume := by
  have hx : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-p.1) * Real.exp (-p.2))
      (Set.Ici 0 ×ˢ Set.Ici 0) volume :=
    l4h_integrableOn_mul_prod l4h_integrableOn_exp_neg_Ici l4h_integrableOn_exp_neg_Ici
  have hu1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) volume :=
    integrableOn_const (by simp)
  have hu : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) volume := by
    have h__ := l4h_integrableOn_mul_prod hu1 hu1
    rw [Measure.volume_eq_prod]
    convert h__ using 1
    · funext p; ring
  have hprod := l4h_integrableOn_mul_prod hx hu
  rw [Measure.volume_eq_prod]
  convert hprod using 1
  · funext q; simp [l4h_dom4]
  · rfl

private lemma l4h_sq_diff_le (x0 x1 : ℝ) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) :
    (x0 - x1) ^ 2 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := by
  have h1 : 0 ≤ x0 * x1 := mul_nonneg hx0 hx1
  have h2 : x0 + x1 ≤ (1 + x0) * (1 + x1) := by nlinarith
  have h3 : (x0 - x1) ^ 2 ≤ (x0 + x1) ^ 2 := by nlinarith
  have h4 : (x0 + x1) ^ 2 ≤ ((1 + x0) * (1 + x1)) ^ 2 := by nlinarith
  have h5 : ((1 + x0) * (1 + x1)) ^ 2 = (1 + x0) ^ 2 * (1 + x1) ^ 2 := by ring
  linarith

private lemma l4h_pref_mul_bound (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ l4h_D4) :
    l4h_pref q * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) ≤ 4225 * l4h_dom4 q := by
  have hx0 : 0 ≤ q.1.1 := hq.1.1
  have hx1 : 0 ≤ q.1.2 := hq.1.2
  have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
  have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
  have hdx : (q.1.1 - q.1.2) ^ 2 ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 :=
    l4h_sq_diff_le q.1.1 q.1.2 hx0 hx1
  have hdu : (q.2.1 - q.2.2) ^ 2 ≤ 1 := by nlinarith
  have hb0 := l4h_one_add_pow4_exp q.1.1 hx0
  have hb1 := l4h_one_add_pow4_exp q.1.2 hx1
  have he : Real.exp (-2 * (q.1.1 + q.1.2)) = Real.exp (-2 * q.1.1) * Real.exp (-2 * q.1.2) := by
    rw [← Real.exp_add]; ring_nf
  unfold l4h_pref l4h_dom4
  rw [he]
  have hdu' : (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
    calc
      (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 ≤ (q.1.1 - q.1.2) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hdu (sq_nonneg _)
      _ ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by linarith
  have hstep1 :
      Real.exp (-2 * q.1.1) * Real.exp (-2 * q.1.2) * (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 *
          ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) ≤
        ((1 + q.1.1) ^ 4 * Real.exp (-2 * q.1.1)) * ((1 + q.1.2) ^ 4 * Real.exp (-2 * q.1.2)) := by
    have hmul :
        (Real.exp (-2 * q.1.1) * Real.exp (-2 * q.1.2) * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2)) *
            ((q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2) ≤
          (Real.exp (-2 * q.1.1) * Real.exp (-2 * q.1.2) * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2)) *
            ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) :=
      mul_le_mul_of_nonneg_left hdu' (by positivity)
    linarith
  have hstep2 :
      ((1 + q.1.1) ^ 4 * Real.exp (-2 * q.1.1)) * ((1 + q.1.2) ^ 4 * Real.exp (-2 * q.1.2)) ≤
        (65 * Real.exp (-q.1.1)) * (65 * Real.exp (-q.1.2)) :=
    mul_le_mul hb0 hb1 (by positivity) (by positivity)
  linarith

private lemma l4h_poly_exp_rem (γ s c0 c1 c2 c3 c4 : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hs0 : 0 ≤ s) (hs4 : s ≤ 4) :
    |Real.exp (-γ * s) * (c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4) -
        (c0 + (c1 - s * c0) * γ)| ≤
      γ ^ 2 * (13 * (|c0| + |c1| + |c2| + |c3| + |c4|)) := by
  have he : |Real.exp (-(γ * s)) - (1 - γ * s)| ≤ (γ * s) ^ 2 / 2 :=
    l4h_exp_neg_approx (γ * s) (mul_nonneg hγ0 hs0)
  have hneg : -γ * s = -(γ * s) := by ring
  rw [hneg]
  set e := Real.exp (-(γ * s)) - (1 - γ * s)
  have hexp_eq : Real.exp (-(γ * s)) = (1 - γ * s) + e := by ring
  rw [hexp_eq]
  have hid :
      ((1 - γ * s) + e) * (c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4) -
          (c0 + (c1 - s * c0) * γ) =
        e * (c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4) +
          (1 - γ * s) * (c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4) - s * c1 * γ ^ 2 := by ring
  rw [hid]
  have hγ2_le : γ ^ 2 ≤ 1 := by nlinarith
  have hγ3 : γ ^ 3 ≤ γ ^ 2 := by
    have : γ ^ 3 = γ ^ 2 * γ := by ring
    rw [this]; exact mul_le_of_le_one_right (sq_nonneg γ) hγ1
  have hγ4 : γ ^ 4 ≤ γ ^ 2 := by
    have : γ ^ 4 = γ ^ 2 * γ ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_right (sq_nonneg γ) hγ2_le
  have hγ3_le1 : γ ^ 3 ≤ 1 := le_trans hγ3 hγ2_le
  have hγ4_le1 : γ ^ 4 ≤ 1 := le_trans hγ4 hγ2_le
  have he_b : |e| ≤ 8 * γ ^ 2 := by
    have hs2 : s ^ 2 ≤ 16 := by nlinarith
    have hmul : (γ * s) ^ 2 = γ ^ 2 * s ^ 2 := by ring
    have : (γ * s) ^ 2 / 2 ≤ 8 * γ ^ 2 := by rw [hmul]; nlinarith [sq_nonneg γ]
    exact le_trans he this
  have hpoly_b : |c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4| ≤
      |c0| + |c1| + |c2| + |c3| + |c4| := by
    have h01 : |c1 * γ| ≤ |c1| := by
      rw [abs_mul, abs_of_nonneg hγ0]; exact mul_le_of_le_one_right (abs_nonneg c1) hγ1
    have h02 : |c2 * γ ^ 2| ≤ |c2| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]; exact mul_le_of_le_one_right (abs_nonneg c2) hγ2_le
    have h03 : |c3 * γ ^ 3| ≤ |c3| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 3)]; exact mul_le_of_le_one_right (abs_nonneg c3) hγ3_le1
    have h04 : |c4 * γ ^ 4| ≤ |c4| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 4)]; exact mul_le_of_le_one_right (abs_nonneg c4) hγ4_le1
    have ht1 := abs_add_le (c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3) (c4 * γ ^ 4)
    have ht2 := abs_add_le (c0 + c1 * γ + c2 * γ ^ 2) (c3 * γ ^ 3)
    have ht3 := abs_add_le (c0 + c1 * γ) (c2 * γ ^ 2)
    have ht4 := abs_add_le c0 (c1 * γ)
    linarith
  have htail_b : |c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4| ≤
      γ ^ 2 * (|c2| + |c3| + |c4|) := by
    have h2 : |c2 * γ ^ 2| = |c2| * γ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg γ)]
    have h3 : |c3 * γ ^ 3| ≤ |c3| * γ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 3)]; exact mul_le_mul_of_nonneg_left hγ3 (abs_nonneg c3)
    have h4 : |c4 * γ ^ 4| ≤ |c4| * γ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hγ0 4)]; exact mul_le_mul_of_nonneg_left hγ4 (abs_nonneg c4)
    have ht1 := abs_add_le (c2 * γ ^ 2 + c3 * γ ^ 3) (c4 * γ ^ 4)
    have ht2 := abs_add_le (c2 * γ ^ 2) (c3 * γ ^ 3)
    linarith
  have h1s : |1 - γ * s| ≤ 5 := by
    rw [abs_le]; constructor <;> nlinarith
  have hterm1 : |e * (c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4)| ≤
      8 * γ ^ 2 * (|c0| + |c1| + |c2| + |c3| + |c4|) := by
    rw [abs_mul]
    exact mul_le_mul he_b hpoly_b (abs_nonneg _) (by positivity)
  have hterm2 : |(1 - γ * s) * (c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4)| ≤
      5 * (γ ^ 2 * (|c2| + |c3| + |c4|)) := by
    rw [abs_mul]
    exact mul_le_mul h1s htail_b (abs_nonneg _) (by positivity)
  have hterm3 : |s * c1 * γ ^ 2| ≤ 4 * |c1| * γ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sq_nonneg γ)]
    have : s * |c1| ≤ 4 * |c1| := mul_le_mul_of_nonneg_right hs4 (abs_nonneg c1)
    exact mul_le_mul_of_nonneg_right this (sq_nonneg γ)
  have htri1 := abs_sub (e * (c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4) +
      (1 - γ * s) * (c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4)) (s * c1 * γ ^ 2)
  have htri2 := abs_add_le (e * (c0 + c1 * γ + c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4))
      ((1 - γ * s) * (c2 * γ ^ 2 + c3 * γ ^ 3 + c4 * γ ^ 4))
  have h00 : 0 ≤ |c0| * γ ^ 2 := by positivity
  have h01 : 0 ≤ |c1| * γ ^ 2 := by positivity
  linarith

private noncomputable def l4h_w0 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  q.1.1 ^ 2 * q.1.2 ^ 2

private noncomputable def l4h_w1 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2 * (q.1.1 + q.1.2)

private noncomputable def l4h_w2 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 - q.2.1) * (1 - q.2.2) * (q.1.1 ^ 2 + q.1.2 ^ 2) +
    ((1 - q.2.1) + (1 - q.2.2)) ^ 2 * q.1.1 * q.1.2

private noncomputable def l4h_w3 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ((1 - q.2.1) + (1 - q.2.2)) * ((1 - q.2.1) * (1 - q.2.2)) * (q.1.1 + q.1.2)

private noncomputable def l4h_w4 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ((1 - q.2.1) * (1 - q.2.2)) ^ 2

private noncomputable def l4h_p0 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (2 : ℝ)⁻¹ * (q.1.1 * q.1.2 ^ 2 + q.1.2 * q.1.1 ^ 2)

private noncomputable def l4h_p1 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (2 : ℝ)⁻¹ * ((1 - q.2.1 - q.2.2) * (q.1.1 ^ 2 + q.1.2 ^ 2) +
    2 * ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2)

private noncomputable def l4h_p2 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (2 : ℝ)⁻¹ * (((1 - q.2.1 - q.2.2) * ((1 - q.2.1) + (1 - q.2.2)) +
    (1 - q.2.1) * (1 - q.2.2)) * (q.1.1 + q.1.2))

private noncomputable def l4h_p3 (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 - q.2.1 - q.2.2) * ((1 - q.2.1) * (1 - q.2.2))

private lemma l4h_monomial_bounds (x0 x1 : ℝ) (hx0 : 0 ≤ x0) (hx1 : 0 ≤ x1) :
    x0 ^ 2 * x1 ^ 2 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 ∧
    x0 * x1 * (x0 + x1) ≤ 2 * ((1 + x0) ^ 2 * (1 + x1) ^ 2) ∧
    x0 ^ 2 + x1 ^ 2 ≤ 2 * ((1 + x0) ^ 2 * (1 + x1) ^ 2) ∧
    x0 * x1 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 ∧
    x0 + x1 ≤ 2 * ((1 + x0) ^ 2 * (1 + x1) ^ 2) ∧
    (1 : ℝ) ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := by
  have ha : 1 ≤ (1 + x0) ^ 2 := by nlinarith
  have hb : 1 ≤ (1 + x1) ^ 2 := by nlinarith
  have h1 : x0 ^ 2 ≤ (1 + x0) ^ 2 := by nlinarith
  have h2 : x1 ^ 2 ≤ (1 + x1) ^ 2 := by nlinarith
  have h3 : x0 ≤ (1 + x0) ^ 2 := by nlinarith
  have h4 : x1 ≤ (1 + x1) ^ 2 := by nlinarith
  have hm1 : x0 ^ 2 * x1 ^ 2 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 :=
    mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hm2a : x0 ^ 2 * x1 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 :=
    mul_le_mul h1 h4 (by positivity) (by positivity)
  have hm2b : x0 * x1 ^ 2 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 :=
    mul_le_mul h3 h2 (by positivity) (by positivity)
  have hm3a : x0 ^ 2 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg (1 + x0)); linarith
  have hm3b : x1 ^ 2 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right ha (sq_nonneg (1 + x1)); linarith
  have hm4 : x0 * x1 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 :=
    mul_le_mul h3 h4 (by positivity) (by positivity)
  have hm5a : x0 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hb (sq_nonneg (1 + x0)); linarith
  have hm5b : x1 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := by
    have := mul_le_mul_of_nonneg_right ha (sq_nonneg (1 + x1)); linarith
  have hm6 : 1 ≤ (1 + x0) ^ 2 * (1 + x1) ^ 2 := by nlinarith
  refine ⟨hm1, ?_, by linarith, hm4, by linarith, hm6⟩
  have : x0 * x1 * (x0 + x1) = x0 ^ 2 * x1 + x0 * x1 ^ 2 := by ring
  linarith

private lemma l4h_weight4_bound (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ l4h_D4) :
    |l4h_weight4 γ q| ≤ 4225 * l4h_dom4 q := by
  have hx0 : 0 ≤ q.1.1 := hq.1.1
  have hx1 : 0 ≤ q.1.2 := hq.1.2
  have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
  have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
  have he : Real.exp (-2 * γ * (q.2.1 + q.2.2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1a : 0 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
  have h1b : 0 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
  have h2a : 0 ≤ q.1.2 + γ * (1 - q.2.1) := by nlinarith
  have h2b : 0 ≤ q.1.2 + γ * (1 - q.2.2) := by nlinarith
  have hprod : 0 ≤ l4h_prodW γ q := by
    unfold l4h_prodW; exact mul_nonneg (mul_nonneg h1a h1b) (mul_nonneg h2a h2b)
  have hprod_le : l4h_prodW γ q ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
    unfold l4h_prodW
    have h1 : q.1.1 + γ * (1 - q.2.1) ≤ 1 + q.1.1 := by nlinarith
    have h2 : q.1.1 + γ * (1 - q.2.2) ≤ 1 + q.1.1 := by nlinarith
    have h3 : q.1.2 + γ * (1 - q.2.1) ≤ 1 + q.1.2 := by nlinarith
    have h4 : q.1.2 + γ * (1 - q.2.2) ≤ 1 + q.1.2 := by nlinarith
    have hm1 : (q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2)) ≤ (1 + q.1.1) ^ 2 := by
      have := mul_le_mul h1 h2 h1b (by linarith); nlinarith
    have hm2 : (q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)) ≤ (1 + q.1.2) ^ 2 := by
      have := mul_le_mul h3 h4 h2b (by linarith); nlinarith
    exact mul_le_mul hm1 hm2 (mul_nonneg h2a h2b) (sq_nonneg _)
  have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
  have hnn : 0 ≤ l4h_weight4 γ q := by
    unfold l4h_weight4; exact mul_nonneg (mul_nonneg hpref_nn (le_of_lt (Real.exp_pos _))) hprod
  rw [abs_of_nonneg hnn]
  unfold l4h_weight4
  calc
    l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * l4h_prodW γ q
      ≤ l4h_pref q * 1 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
        have hm1 : l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) ≤ l4h_pref q * 1 :=
          mul_le_mul_of_nonneg_left he hpref_nn
        exact mul_le_mul hm1 hprod_le hprod (by linarith)
    _ = l4h_pref q * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by ring
    _ ≤ 4225 * l4h_dom4 q := l4h_pref_mul_bound q hq

private lemma l4h_integrableOn_weight4 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IntegrableOn (l4h_weight4 γ) l4h_D4 volume := by
  refine (l4h_integrableOn_dom4.const_mul 4225).mono' ?_ ?_
  · have hc : Continuous (l4h_weight4 γ) := by
      unfold l4h_weight4 l4h_pref l4h_prodW; fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem l4h_measurableSet_D4] with q hq
    simpa [Real.norm_eq_abs] using l4h_weight4_bound γ hγ0 hγ1 q hq

private lemma l4h_integrableOn_pInt4 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IntegrableOn (l4h_pInt4 γ) l4h_D4 volume := by
  refine (l4h_integrableOn_dom4.const_mul (8 * 4225)).mono' ?_ ?_
  · have hc : Continuous (l4h_pInt4 γ) := by
      unfold l4h_pInt4 l4h_pref l4h_prodP; fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem l4h_measurableSet_D4] with q hq
    rw [Real.norm_eq_abs]
    have hx0 : 0 ≤ q.1.1 := hq.1.1
    have hx1 : 0 ≤ q.1.2 := hq.1.2
    have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
    have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
    have he : Real.exp (-2 * γ * (q.2.1 + q.2.2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hprod_b : |l4h_prodP γ q| ≤ 8 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
      unfold l4h_prodP
      have ha0 : |q.1.1 + γ * (1 - q.2.1 - q.2.2)| ≤ 1 + q.1.1 := by
        rw [abs_le]; constructor <;> nlinarith
      have ha1 : |q.1.2 + γ * (1 - q.2.1 - q.2.2)| ≤ 1 + q.1.2 := by
        rw [abs_le]; constructor <;> nlinarith
      have h1a : 0 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
      have h1b : 0 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
      have h2a : 0 ≤ q.1.2 + γ * (1 - q.2.1) := by nlinarith
      have h2b : 0 ≤ q.1.2 + γ * (1 - q.2.2) := by nlinarith
      have hb1 : |(q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))| ≤ (1 + q.1.2) ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg h2a h2b)]
        have := mul_le_mul (by nlinarith : q.1.2 + γ * (1 - q.2.1) ≤ 1 + q.1.2)
          (by nlinarith : q.1.2 + γ * (1 - q.2.2) ≤ 1 + q.1.2) h2b (by linarith)
        nlinarith
      have hb0 : |(q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))| ≤ (1 + q.1.1) ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg h1a h1b)]
        have := mul_le_mul (by nlinarith : q.1.1 + γ * (1 - q.2.1) ≤ 1 + q.1.1)
          (by nlinarith : q.1.1 + γ * (1 - q.2.2) ≤ 1 + q.1.1) h1b (by linarith)
        nlinarith
      have hm1 : |(q.1.1 + γ * (1 - q.2.1 - q.2.2)) *
          ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)))| ≤
          (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
        rw [abs_mul]
        have h := mul_le_mul ha0 hb1 (abs_nonneg _) (by linarith)
        have hle : 1 + q.1.1 ≤ (1 + q.1.1) ^ 2 := by nlinarith
        exact le_trans h (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
      have hm2 : |(q.1.2 + γ * (1 - q.2.1 - q.2.2)) *
          ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2)))| ≤
          (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
        rw [abs_mul]
        have h := mul_le_mul ha1 hb0 (abs_nonneg _) (by linarith)
        have hle : 1 + q.1.2 ≤ (1 + q.1.2) ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_right hle (sq_nonneg (1 + q.1.1))
        linarith
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
      have htri := abs_add_le
        ((q.1.1 + γ * (1 - q.2.1 - q.2.2)) *
          ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))))
        ((q.1.2 + γ * (1 - q.2.1 - q.2.2)) *
          ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))))
      have hsq_nn : 0 ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by positivity
      linarith
    unfold l4h_pInt4
    have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hpref_nn,
      abs_of_nonneg (le_of_lt (Real.exp_pos _))]
    have hpm := l4h_pref_mul_bound q hq
    have hm1 : l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) ≤ l4h_pref q * 1 :=
      mul_le_mul_of_nonneg_left he hpref_nn
    have hm2 := mul_le_mul hm1 hprod_b (abs_nonneg _) (by linarith)
    linarith

private lemma l4h_integrableOn_lInt4 (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    IntegrableOn (l4h_lInt4 γ) l4h_D4 volume := by
  refine (l4h_integrableOn_dom4.const_mul (γ⁻¹ * 4225)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ l4h_measurableSet_D4
    unfold l4h_lInt4 l4h_pref
    refine ContinuousOn.mul ?_ ?_
    · fun_prop
    · refine ContinuousOn.add ?_ ?_
      · refine ContinuousOn.mul (by fun_prop) ?_
        refine ContinuousOn.inv₀ (by fun_prop) ?_
        intro q hq; have : 0 ≤ q.1.1 := hq.1.1; linarith
      · refine ContinuousOn.mul (by fun_prop) ?_
        refine ContinuousOn.inv₀ (by fun_prop) ?_
        intro q hq; have : 0 ≤ q.1.2 := hq.1.2; linarith
  · filter_upwards [ae_restrict_mem l4h_measurableSet_D4] with q hq
    rw [Real.norm_eq_abs]
    have hx0 : 0 ≤ q.1.1 := hq.1.1
    have hx1 : 0 ≤ q.1.2 := hq.1.2
    have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
    have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
    have h1a : 0 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
    have h1b : 0 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
    have h2a : 0 ≤ q.1.2 + γ * (1 - q.2.1) := by nlinarith
    have h2b : 0 ≤ q.1.2 + γ * (1 - q.2.2) := by nlinarith
    have h5 : 0 < γ + q.1.1 := by linarith
    have h6 : 0 < γ + q.1.2 := by linarith
    have hnn_sum : 0 ≤ ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
        ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ := by
      exact add_nonneg (mul_nonneg (mul_nonneg h2a h2b) (inv_nonneg.mpr (le_of_lt h5)))
        (mul_nonneg (mul_nonneg h1a h1b) (inv_nonneg.mpr (le_of_lt h6)))
    have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
    have hnn : 0 ≤ l4h_lInt4 γ q := by
      unfold l4h_lInt4
      have huu_nn : 0 ≤ q.2.1 * q.2.2 := mul_nonneg hu0.1 hu1.1
      have : 0 ≤ l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹ :=
        by positivity
      exact mul_nonneg this hnn_sum
    rw [abs_of_nonneg hnn]
    have he : Real.exp (-2 * γ * (q.2.1 + q.2.2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hu : q.2.1 * q.2.2 ≤ 1 := by nlinarith
    have hi0 : (γ + q.1.1)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ0 (by linarith)
    have hi1 : (γ + q.1.2)⁻¹ ≤ γ⁻¹ := inv_anti₀ hγ0 (by linarith)
    have hb1 : (q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)) ≤ (1 + q.1.2) ^ 2 := by
      have := mul_le_mul (by nlinarith : q.1.2 + γ * (1 - q.2.1) ≤ 1 + q.1.2)
        (by nlinarith : q.1.2 + γ * (1 - q.2.2) ≤ 1 + q.1.2) h2b (by linarith)
      nlinarith
    have hb0 : (q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2)) ≤ (1 + q.1.1) ^ 2 := by
      have := mul_le_mul (by nlinarith : q.1.1 + γ * (1 - q.2.1) ≤ 1 + q.1.1)
        (by nlinarith : q.1.1 + γ * (1 - q.2.2) ≤ 1 + q.1.1) h1b (by linarith)
      nlinarith
    have hsum :
        ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
          ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ ≤
          2 * γ⁻¹ * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
      have ht1 : ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ ≤
          (1 + q.1.2) ^ 2 * γ⁻¹ :=
        mul_le_mul hb1 hi0 (inv_nonneg.mpr (le_of_lt h5)) (sq_nonneg _)
      have ht2 : ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ ≤
          (1 + q.1.1) ^ 2 * γ⁻¹ :=
        mul_le_mul hb0 hi1 (inv_nonneg.mpr (le_of_lt h6)) (sq_nonneg _)
      have hsq : (1 + q.1.1) ^ 2 + (1 + q.1.2) ^ 2 ≤ 2 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
        have ha : 1 ≤ (1 + q.1.1) ^ 2 := by nlinarith
        have hb : 1 ≤ (1 + q.1.2) ^ 2 := by nlinarith
        have h1 := mul_le_mul_of_nonneg_left hb (sq_nonneg (1 + q.1.1))
        have h2 := mul_le_mul_of_nonneg_right ha (sq_nonneg (1 + q.1.2))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (le_of_lt hγ0))
      linarith
    have hpm := l4h_pref_mul_bound q hq
    have hfac : Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2) ≤ 1 := by
      have := mul_le_mul he hu (mul_nonneg hu0.1 hu1.1) (by norm_num); linarith
    have hfac_pref : l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹ ≤
        l4h_pref q * (2 : ℝ)⁻¹ := by
      have : l4h_pref q * (Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2)) ≤ l4h_pref q * 1 :=
        mul_le_mul_of_nonneg_left hfac hpref_nn
      linarith
    unfold l4h_lInt4
    have hstep := mul_le_mul hfac_pref hsum hnn_sum (by positivity)
    have hstep2 : l4h_pref q * (2 : ℝ)⁻¹ * (2 * γ⁻¹ * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2)) =
        γ⁻¹ * (l4h_pref q * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2)) := by ring
    have hstep3 := mul_le_mul_of_nonneg_left hpm (inv_nonneg.mpr (le_of_lt hγ0))
    linarith

private lemma l4h_N1_decomp (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (∫ q in l4h_D4, l4h_weight4 γ q * ((2 : ℝ)⁻¹ * ((γ + q.1.1)⁻¹ + (γ + q.1.2)⁻¹))) =
      (∫ q in l4h_D4, l4h_pInt4 γ q) + γ ^ 2 * (∫ q in l4h_D4, l4h_lInt4 γ q) := by
  rw [setIntegral_congr_fun l4h_measurableSet_D4 (l4h_N1_integrand_eq γ hγ0)]
  rw [integral_add (l4h_integrableOn_pInt4 γ (le_of_lt hγ0) hγ1)
    ((l4h_integrableOn_lInt4 γ hγ0 hγ1).const_mul (γ ^ 2))]
  rw [integral_const_mul]

private lemma l4h_w_bounds (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ l4h_D4) :
    |l4h_w0 q| ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 ∧
    |l4h_w1 q| ≤ 4 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) ∧
    |l4h_w2 q| ≤ 6 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) ∧
    |l4h_w3 q| ≤ 4 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) ∧
    |l4h_w4 q| ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
  have hx0 : 0 ≤ q.1.1 := hq.1.1
  have hx1 : 0 ≤ q.1.2 := hq.1.2
  have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
  have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
  have ha0 : 0 ≤ 1 - q.2.1 := by linarith
  have ha1 : 1 - q.2.1 ≤ 1 := by linarith
  have hb0 : 0 ≤ 1 - q.2.2 := by linarith
  have hb1 : 1 - q.2.2 ≤ 1 := by linarith
  have hab_nn : 0 ≤ (1 - q.2.1) + (1 - q.2.2) := by linarith
  have hab_le : (1 - q.2.1) + (1 - q.2.2) ≤ 2 := by linarith
  have hprod_nn : 0 ≤ (1 - q.2.1) * (1 - q.2.2) := mul_nonneg ha0 hb0
  have hprod_le : (1 - q.2.1) * (1 - q.2.2) ≤ 1 := by nlinarith
  obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := l4h_monomial_bounds q.1.1 q.1.2 hx0 hx1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold l4h_w0; rw [abs_of_nonneg (by positivity)]; exact hm1
  · unfold l4h_w1
    have hnn : 0 ≤ ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2 * (q.1.1 + q.1.2) := by positivity
    rw [abs_of_nonneg hnn]
    have heq : ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2 * (q.1.1 + q.1.2) =
        ((1 - q.2.1) + (1 - q.2.2)) * (q.1.1 * q.1.2 * (q.1.1 + q.1.2)) := by ring
    rw [heq]
    have h := mul_le_mul hab_le hm2 (by positivity) (by norm_num)
    linarith
  · unfold l4h_w2
    have hnn : 0 ≤ (1 - q.2.1) * (1 - q.2.2) * (q.1.1 ^ 2 + q.1.2 ^ 2) +
        ((1 - q.2.1) + (1 - q.2.2)) ^ 2 * q.1.1 * q.1.2 := by positivity
    rw [abs_of_nonneg hnn]
    have ht1 : (1 - q.2.1) * (1 - q.2.2) * (q.1.1 ^ 2 + q.1.2 ^ 2) ≤
        1 * (2 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2)) :=
      mul_le_mul hprod_le hm3 (by positivity) (by norm_num)
    have hsq : ((1 - q.2.1) + (1 - q.2.2)) ^ 2 ≤ 4 := by nlinarith
    have ht2 : ((1 - q.2.1) + (1 - q.2.2)) ^ 2 * (q.1.1 * q.1.2) ≤
        4 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) :=
      mul_le_mul hsq hm4 (by positivity) (by norm_num)
    linarith
  · unfold l4h_w3
    have hnn : 0 ≤ ((1 - q.2.1) + (1 - q.2.2)) * ((1 - q.2.1) * (1 - q.2.2)) * (q.1.1 + q.1.2) :=
      by positivity
    rw [abs_of_nonneg hnn]
    have hc : ((1 - q.2.1) + (1 - q.2.2)) * ((1 - q.2.1) * (1 - q.2.2)) ≤ 2 := by
      have := mul_le_mul hab_le hprod_le hprod_nn (by norm_num); linarith
    have h := mul_le_mul hc hm5 (by positivity) (by norm_num)
    linarith
  · unfold l4h_w4
    rw [abs_of_nonneg (sq_nonneg _)]
    have : ((1 - q.2.1) * (1 - q.2.2)) ^ 2 ≤ 1 := by nlinarith
    linarith

private lemma l4h_p_bounds (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ l4h_D4) :
    |l4h_p0 q| ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 ∧
    |l4h_p1 q| ≤ 3 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) ∧
    |l4h_p2 q| ≤ 3 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) ∧
    |l4h_p3 q| ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
  have hx0 : 0 ≤ q.1.1 := hq.1.1
  have hx1 : 0 ≤ q.1.2 := hq.1.2
  have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
  have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
  have ha0 : 0 ≤ 1 - q.2.1 := by linarith
  have hb0 : 0 ≤ 1 - q.2.2 := by linarith
  have hab_nn : 0 ≤ (1 - q.2.1) + (1 - q.2.2) := by linarith
  have hab_le : (1 - q.2.1) + (1 - q.2.2) ≤ 2 := by linarith
  have hprod_nn : 0 ≤ (1 - q.2.1) * (1 - q.2.2) := mul_nonneg ha0 hb0
  have hprod_le : (1 - q.2.1) * (1 - q.2.2) ≤ 1 := by nlinarith
  have hd : |1 - q.2.1 - q.2.2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨_, hm2, hm3, hm4, hm5, hm6⟩ := l4h_monomial_bounds q.1.1 q.1.2 hx0 hx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold l4h_p0
    rw [abs_of_nonneg (by positivity)]
    have : q.1.1 * q.1.2 ^ 2 + q.1.2 * q.1.1 ^ 2 = q.1.1 * q.1.2 * (q.1.1 + q.1.2) := by ring
    linarith
  · unfold l4h_p1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have ht1 : |(1 - q.2.1 - q.2.2) * (q.1.1 ^ 2 + q.1.2 ^ 2)| ≤
        2 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg q.1.1) (sq_nonneg q.1.2))]
      have := mul_le_mul hd hm3 (add_nonneg (sq_nonneg q.1.1) (sq_nonneg q.1.2)) (by norm_num); linarith
    have ht2 : |2 * ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2| ≤
        4 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
      have hnn : 0 ≤ 2 * ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2 := by positivity
      rw [abs_of_nonneg hnn]
      have heq : 2 * ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2 =
          (2 * ((1 - q.2.1) + (1 - q.2.2))) * (q.1.1 * q.1.2) := by ring
      rw [heq]
      exact mul_le_mul (by linarith) hm4 (by positivity) (by norm_num)
    have htri := abs_add_le ((1 - q.2.1 - q.2.2) * (q.1.1 ^ 2 + q.1.2 ^ 2))
      (2 * ((1 - q.2.1) + (1 - q.2.2)) * q.1.1 * q.1.2)
    linarith
  · unfold l4h_p2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
    have hc : |(1 - q.2.1 - q.2.2) * ((1 - q.2.1) + (1 - q.2.2)) + (1 - q.2.1) * (1 - q.2.2)| ≤ 3 := by
      have ht1 : |(1 - q.2.1 - q.2.2) * ((1 - q.2.1) + (1 - q.2.2))| ≤ 2 := by
        rw [abs_mul, abs_of_nonneg hab_nn]
        have := mul_le_mul hd hab_le hab_nn (by norm_num); linarith
      have ht2 : |(1 - q.2.1) * (1 - q.2.2)| ≤ 1 := by rw [abs_of_nonneg hprod_nn]; exact hprod_le
      have htri := abs_add_le ((1 - q.2.1 - q.2.2) * ((1 - q.2.1) + (1 - q.2.2)))
        ((1 - q.2.1) * (1 - q.2.2))
      linarith
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ q.1.1 + q.1.2)]
    have h := mul_le_mul hc hm5 (by positivity) (by norm_num)
    linarith
  · unfold l4h_p3
    rw [abs_mul, abs_of_nonneg hprod_nn]
    have h : |1 - q.2.1 - q.2.2| * ((1 - q.2.1) * (1 - q.2.2)) ≤ 1 := by
      have := mul_le_mul hd hprod_le hprod_nn (by norm_num); linarith
    linarith

private lemma l4h_Z_approx :
    ∃ (B0 B1 KZ : ℝ), 0 ≤ KZ ∧
      B0 = ∫ q in l4h_D4, l4h_weight4 0 q ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
        |(∫ q in l4h_D4, l4h_weight4 γ q) - (B0 + B1 * γ)| ≤ KZ * γ ^ 2 := by
  let f0 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => l4h_pref q * l4h_w0 q
  let f1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q => l4h_pref q * (l4h_w1 q - 2 * (q.2.1 + q.2.2) * l4h_w0 q)
  have hf0_eq : ∀ q, l4h_weight4 0 q = f0 q := by
    intro q
    dsimp only [f0]
    unfold l4h_weight4 l4h_prodW l4h_w0
    simp only [zero_mul, add_zero, mul_zero, Real.exp_zero, mul_one]
    ring
  have hf0_int : IntegrableOn f0 l4h_D4 volume := by
    have := l4h_integrableOn_weight4 0 le_rfl (by norm_num)
    exact this.congr_fun (fun q _ => hf0_eq q) l4h_measurableSet_D4
  have hf1_int : IntegrableOn f1 l4h_D4 volume := by
    refine (l4h_integrableOn_dom4.const_mul (8 * 4225)).mono' ?_ ?_
    · have hc : Continuous f1 := by
        dsimp [f1]; unfold l4h_pref l4h_w1 l4h_w0; fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem l4h_measurableSet_D4] with q hq
      rw [Real.norm_eq_abs]
      have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
      have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
      obtain ⟨hw0, hw1, _, _, _⟩ := l4h_w_bounds q hq
      have hs0 : 0 ≤ 2 * (q.2.1 + q.2.2) := by linarith
      have hs4 : 2 * (q.2.1 + q.2.2) ≤ 4 := by linarith
      have hb : |l4h_w1 q - 2 * (q.2.1 + q.2.2) * l4h_w0 q| ≤
          8 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
        have htri := abs_sub (l4h_w1 q) (2 * (q.2.1 + q.2.2) * l4h_w0 q)
        have h2 : |2 * (q.2.1 + q.2.2) * l4h_w0 q| ≤ 4 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
          rw [abs_mul, abs_of_nonneg hs0]
          exact mul_le_mul hs4 hw0 (abs_nonneg _) (by norm_num)
        linarith
      have hpm := l4h_pref_mul_bound q hq
      have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
      dsimp [f1]
      rw [abs_mul, abs_of_nonneg hpref_nn]
      have hm := mul_le_mul_of_nonneg_left hb hpref_nn
      linarith
  refine ⟨∫ q in l4h_D4, f0 q, ∫ q in l4h_D4, f1 q,
    (13 * 16 * 4225) * (∫ q in l4h_D4, l4h_dom4 q), ?_, ?_, ?_⟩
  · have : 0 ≤ ∫ q in l4h_D4, l4h_dom4 q :=
      setIntegral_nonneg l4h_measurableSet_D4 (fun q _ => by unfold l4h_dom4; positivity)
    positivity
  · exact setIntegral_congr_fun l4h_measurableSet_D4 (fun q _ => (hf0_eq q).symm)
  · intro γ hγ0 hγ1
    have hdiff :
        (∫ q in l4h_D4, l4h_weight4 γ q) - ((∫ q in l4h_D4, f0 q) + (∫ q in l4h_D4, f1 q) * γ) =
          ∫ q in l4h_D4, (l4h_weight4 γ q - (f0 q + γ * f1 q)) := by
      have hcm : (∫ a in l4h_D4, f1 a * γ) = ∫ a in l4h_D4, γ * f1 a :=
        setIntegral_congr_fun l4h_measurableSet_D4 (fun a _ => mul_comm _ _)
      have hfn : (∫ a in l4h_D4, f0 a + γ * f1 a) = ∫ a in l4h_D4, (f0 + fun x => γ * f1 x) a :=
        setIntegral_congr_fun l4h_measurableSet_D4 (fun a _ => rfl)
      have hfn2 : (∫ q in l4h_D4, l4h_weight4 γ q - (f0 + fun x => γ * f1 x) q) = ∫ q in l4h_D4, (l4h_weight4 γ q - (f0 q + γ * f1 q)) :=
        setIntegral_congr_fun l4h_measurableSet_D4 (fun a _ => rfl)
      rw [← integral_mul_const, hcm, ← integral_add hf0_int (hf1_int.const_mul γ), hfn,
        ← integral_sub (l4h_integrableOn_weight4 γ hγ0 hγ1) (hf0_int.add (hf1_int.const_mul γ)), hfn2]
    rw [hdiff]
    have hbound : ∀ q ∈ l4h_D4,
        |l4h_weight4 γ q - (f0 q + γ * f1 q)| ≤ (γ ^ 2 * (13 * 16 * 4225)) * l4h_dom4 q := by
      intro q hq
      have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
      have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
      have hpoly : l4h_prodW γ q =
          l4h_w0 q + l4h_w1 q * γ + l4h_w2 q * γ ^ 2 + l4h_w3 q * γ ^ 3 + l4h_w4 q * γ ^ 4 := by
        unfold l4h_prodW l4h_w0 l4h_w1 l4h_w2 l4h_w3 l4h_w4; ring
      have hfac :
          l4h_weight4 γ q - (f0 q + γ * f1 q) =
            l4h_pref q *
              (Real.exp (-γ * (2 * (q.2.1 + q.2.2))) *
                  (l4h_w0 q + l4h_w1 q * γ + l4h_w2 q * γ ^ 2 + l4h_w3 q * γ ^ 3 +
                    l4h_w4 q * γ ^ 4) -
                (l4h_w0 q + (l4h_w1 q - 2 * (q.2.1 + q.2.2) * l4h_w0 q) * γ)) := by
        unfold l4h_weight4; dsimp [f0, f1]; rw [hpoly]
        have : -2 * γ * (q.2.1 + q.2.2) = -γ * (2 * (q.2.1 + q.2.2)) := by ring
        rw [this]; ring
      rw [hfac, abs_mul, abs_of_nonneg (by unfold l4h_pref; positivity)]
      have hrem := l4h_poly_exp_rem γ (2 * (q.2.1 + q.2.2))
        (l4h_w0 q) (l4h_w1 q) (l4h_w2 q) (l4h_w3 q) (l4h_w4 q)
        hγ0 hγ1 (by linarith) (by linarith)
      obtain ⟨hw0, hw1, hw2, hw3, hw4⟩ := l4h_w_bounds q hq
      have hsum_w : |l4h_w0 q| + |l4h_w1 q| + |l4h_w2 q| + |l4h_w3 q| + |l4h_w4 q| ≤
          16 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by linarith
      have hrem2 :
          |Real.exp (-γ * (2 * (q.2.1 + q.2.2))) *
              (l4h_w0 q + l4h_w1 q * γ + l4h_w2 q * γ ^ 2 + l4h_w3 q * γ ^ 3 + l4h_w4 q * γ ^ 4) -
            (l4h_w0 q + (l4h_w1 q - 2 * (q.2.1 + q.2.2) * l4h_w0 q) * γ)| ≤
          γ ^ 2 * (13 * 16) * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_w (by positivity : 0 ≤ γ ^ 2 * 13)
        linarith
      have hpm := l4h_pref_mul_bound q hq
      have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
      have hm1 := mul_le_mul_of_nonneg_left hrem2 hpref_nn
      have hm2 := mul_le_mul_of_nonneg_left hpm (by positivity : 0 ≤ γ ^ 2 * (13 * 16))
      linarith
    calc
      |∫ q in l4h_D4, (l4h_weight4 γ q - (f0 q + γ * f1 q))|
        ≤ ∫ q in l4h_D4, |l4h_weight4 γ q - (f0 q + γ * f1 q)| := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun q => l4h_weight4 γ q - (f0 q + γ * f1 q)))
      _ ≤ ∫ q in l4h_D4, (γ ^ 2 * (13 * 16 * 4225)) * l4h_dom4 q := by
          refine setIntegral_mono_on ?_ (l4h_integrableOn_dom4.const_mul _) l4h_measurableSet_D4 hbound
          exact ((l4h_integrableOn_weight4 γ hγ0 hγ1).sub (hf0_int.add (hf1_int.const_mul γ))).abs
      _ = (13 * 16 * 4225) * (∫ q in l4h_D4, l4h_dom4 q) * γ ^ 2 := by
          rw [integral_const_mul]; ring

private lemma l4h_P_approx :
    ∃ (A0 A1 KP : ℝ), 0 ≤ KP ∧
      A0 = ∫ q in l4h_D4, l4h_pInt4 0 q ∧
      ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 →
        |(∫ q in l4h_D4, l4h_pInt4 γ q) - (A0 + A1 * γ)| ≤ KP * γ ^ 2 := by
  let g0 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q => l4h_pref q * l4h_p0 q
  let g1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q => l4h_pref q * (l4h_p1 q - 2 * (q.2.1 + q.2.2) * l4h_p0 q)
  have hg0_eq : ∀ q, l4h_pInt4 0 q = g0 q := by
    intro q
    dsimp only [g0]
    unfold l4h_pInt4 l4h_prodP l4h_p0
    simp only [zero_mul, add_zero, mul_zero, Real.exp_zero, mul_one]
    ring
  have hg0_int : IntegrableOn g0 l4h_D4 volume := by
    have := l4h_integrableOn_pInt4 0 le_rfl (by norm_num)
    exact this.congr_fun (fun q _ => hg0_eq q) l4h_measurableSet_D4
  have hg1_int : IntegrableOn g1 l4h_D4 volume := by
    refine (l4h_integrableOn_dom4.const_mul (7 * 4225)).mono' ?_ ?_
    · have hc : Continuous g1 := by
        dsimp [g1]; unfold l4h_pref l4h_p1 l4h_p0; fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem l4h_measurableSet_D4] with q hq
      rw [Real.norm_eq_abs]
      have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
      have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
      obtain ⟨hp0, hp1, _, _⟩ := l4h_p_bounds q hq
      have hs0 : 0 ≤ 2 * (q.2.1 + q.2.2) := by linarith
      have hs4 : 2 * (q.2.1 + q.2.2) ≤ 4 := by linarith
      have hb : |l4h_p1 q - 2 * (q.2.1 + q.2.2) * l4h_p0 q| ≤
          7 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
        have htri := abs_sub (l4h_p1 q) (2 * (q.2.1 + q.2.2) * l4h_p0 q)
        have h2 : |2 * (q.2.1 + q.2.2) * l4h_p0 q| ≤ 4 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
          rw [abs_mul, abs_of_nonneg hs0]
          exact mul_le_mul hs4 hp0 (abs_nonneg _) (by norm_num)
        linarith
      have hpm := l4h_pref_mul_bound q hq
      have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
      dsimp [g1]
      rw [abs_mul, abs_of_nonneg hpref_nn]
      have hm := mul_le_mul_of_nonneg_left hb hpref_nn
      linarith
  refine ⟨∫ q in l4h_D4, g0 q, ∫ q in l4h_D4, g1 q,
    (13 * 8 * 4225) * (∫ q in l4h_D4, l4h_dom4 q), ?_, ?_, ?_⟩
  · have : 0 ≤ ∫ q in l4h_D4, l4h_dom4 q :=
      setIntegral_nonneg l4h_measurableSet_D4 (fun q _ => by unfold l4h_dom4; positivity)
    positivity
  · exact setIntegral_congr_fun l4h_measurableSet_D4 (fun q _ => (hg0_eq q).symm)
  · intro γ hγ0 hγ1
    have hdiff :
        (∫ q in l4h_D4, l4h_pInt4 γ q) - ((∫ q in l4h_D4, g0 q) + (∫ q in l4h_D4, g1 q) * γ) =
          ∫ q in l4h_D4, (l4h_pInt4 γ q - (g0 q + γ * g1 q)) := by
      have hcm : (∫ a in l4h_D4, g1 a * γ) = ∫ a in l4h_D4, γ * g1 a :=
        setIntegral_congr_fun l4h_measurableSet_D4 (fun a _ => mul_comm _ _)
      have hfn : (∫ a in l4h_D4, g0 a + γ * g1 a) = ∫ a in l4h_D4, (g0 + fun x => γ * g1 x) a :=
        setIntegral_congr_fun l4h_measurableSet_D4 (fun a _ => rfl)
      have hfn2 : (∫ q in l4h_D4, l4h_pInt4 γ q - (g0 + fun x => γ * g1 x) q) = ∫ q in l4h_D4, (l4h_pInt4 γ q - (g0 q + γ * g1 q)) :=
        setIntegral_congr_fun l4h_measurableSet_D4 (fun a _ => rfl)
      rw [← integral_mul_const, hcm, ← integral_add hg0_int (hg1_int.const_mul γ), hfn,
        ← integral_sub (l4h_integrableOn_pInt4 γ hγ0 hγ1) (hg0_int.add (hg1_int.const_mul γ)), hfn2]
    rw [hdiff]
    have hbound : ∀ q ∈ l4h_D4,
        |l4h_pInt4 γ q - (g0 q + γ * g1 q)| ≤ (γ ^ 2 * (13 * 8 * 4225)) * l4h_dom4 q := by
      intro q hq
      have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
      have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
      have hpoly : l4h_prodP γ q =
          l4h_p0 q + l4h_p1 q * γ + l4h_p2 q * γ ^ 2 + l4h_p3 q * γ ^ 3 + 0 * γ ^ 4 := by
        unfold l4h_prodP l4h_p0 l4h_p1 l4h_p2 l4h_p3; ring
      have hfac :
          l4h_pInt4 γ q - (g0 q + γ * g1 q) =
            l4h_pref q *
              (Real.exp (-γ * (2 * (q.2.1 + q.2.2))) *
                  (l4h_p0 q + l4h_p1 q * γ + l4h_p2 q * γ ^ 2 + l4h_p3 q * γ ^ 3 + 0 * γ ^ 4) -
                (l4h_p0 q + (l4h_p1 q - 2 * (q.2.1 + q.2.2) * l4h_p0 q) * γ)) := by
        unfold l4h_pInt4; dsimp [g0, g1]; rw [hpoly]
        have : -2 * γ * (q.2.1 + q.2.2) = -γ * (2 * (q.2.1 + q.2.2)) := by ring
        rw [this]; ring
      rw [hfac, abs_mul, abs_of_nonneg (by unfold l4h_pref; positivity)]
      have hrem := l4h_poly_exp_rem γ (2 * (q.2.1 + q.2.2))
        (l4h_p0 q) (l4h_p1 q) (l4h_p2 q) (l4h_p3 q) 0
        hγ0 hγ1 (by linarith) (by linarith)
      obtain ⟨hp0, hp1, hp2, hp3⟩ := l4h_p_bounds q hq
      have hsum_p : |l4h_p0 q| + |l4h_p1 q| + |l4h_p2 q| + |l4h_p3 q| + |(0 : ℝ)| ≤
          8 * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by simp only [abs_zero]; linarith
      have hrem2 :
          |Real.exp (-γ * (2 * (q.2.1 + q.2.2))) *
              (l4h_p0 q + l4h_p1 q * γ + l4h_p2 q * γ ^ 2 + l4h_p3 q * γ ^ 3 + 0 * γ ^ 4) -
            (l4h_p0 q + (l4h_p1 q - 2 * (q.2.1 + q.2.2) * l4h_p0 q) * γ)| ≤
          γ ^ 2 * (13 * 8) * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_p (by positivity : 0 ≤ γ ^ 2 * 13)
        linarith
      have hpm := l4h_pref_mul_bound q hq
      have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
      have hm1 := mul_le_mul_of_nonneg_left hrem2 hpref_nn
      have hm2 := mul_le_mul_of_nonneg_left hpm (by positivity : 0 ≤ γ ^ 2 * (13 * 8))
      linarith
    calc
      |∫ q in l4h_D4, (l4h_pInt4 γ q - (g0 q + γ * g1 q))|
        ≤ ∫ q in l4h_D4, |l4h_pInt4 γ q - (g0 q + γ * g1 q)| := by
          simpa [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (fun q => l4h_pInt4 γ q - (g0 q + γ * g1 q)))
      _ ≤ ∫ q in l4h_D4, (γ ^ 2 * (13 * 8 * 4225)) * l4h_dom4 q := by
          refine setIntegral_mono_on ?_ (l4h_integrableOn_dom4.const_mul _) l4h_measurableSet_D4 hbound
          exact ((l4h_integrableOn_pInt4 γ hγ0 hγ1).sub (hg0_int.add (hg1_int.const_mul γ))).abs
      _ = (13 * 8 * 4225) * (∫ q in l4h_D4, l4h_dom4 q) * γ ^ 2 := by
          rw [integral_const_mul]; ring

private lemma l4h_Z_pos (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 < ∫ q in l4h_D4, l4h_weight4 γ q := by
  have hlow : ∀ q ∈ l4h_S_pos, Real.exp (-12) / 16 ≤ l4h_weight4 γ q := by
    intro q hq
    rcases hq with ⟨⟨hx0, hx1⟩, ⟨hu0, hu1⟩⟩
    simp only [Set.mem_Icc] at hx0 hx1 hu0 hu1
    unfold l4h_weight4 l4h_pref l4h_prodW
    have hexp : Real.exp (-12) ≤ Real.exp (-2 * (q.1.1 + q.1.2)) * Real.exp (-2 * γ * (q.2.1 + q.2.2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hdx : 1 ≤ (q.1.1 - q.1.2) ^ 2 := by nlinarith
    have hdu : (1 : ℝ) / 16 ≤ (q.2.1 - q.2.2) ^ 2 := by nlinarith
    have hp1 : (1 : ℝ) / 2 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
    have hp2 : (1 : ℝ) / 2 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
    have hp3 : 2 ≤ q.1.2 + γ * (1 - q.2.1) := by nlinarith
    have hp4 : 2 ≤ q.1.2 + γ * (1 - q.2.2) := by nlinarith
    have hpa : (1 : ℝ) / 4 ≤ (q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2)) := by nlinarith
    have hpb : 4 ≤ (q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)) := by nlinarith
    have hprod : 1 ≤ ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) *
        ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) := by nlinarith
    have hre : Real.exp (-2 * (q.1.1 + q.1.2)) * (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 *
        Real.exp (-2 * γ * (q.2.1 + q.2.2)) *
        (((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) *
          ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)))) =
      (Real.exp (-2 * (q.1.1 + q.1.2)) * Real.exp (-2 * γ * (q.2.1 + q.2.2))) *
        ((q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2) *
        (((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) *
          ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)))) := by ring
    rw [hre]
    have hm1 : Real.exp (-12) * ((1 : ℝ) / 16) ≤
        (Real.exp (-2 * (q.1.1 + q.1.2)) * Real.exp (-2 * γ * (q.2.1 + q.2.2))) *
          ((q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2) :=
      mul_le_mul hexp (by nlinarith) (by norm_num) (by positivity)
    have hm2 := mul_le_mul hm1 hprod (by norm_num) (by positivity)
    linarith
  have hvolcalc : volume l4h_S_pos = ENNReal.ofReal (1 / 32) := by
    unfold l4h_S_pos
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod ℝ ℝ,
      Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hvol : 0 < (volume l4h_S_pos).toReal := by
    rw [hvolcalc]
    norm_num
  have hfin : volume l4h_S_pos ≠ ⊤ := by
    rw [hvolcalc]
    exact ENNReal.ofReal_ne_top
  have hmono1 :
      ∫ _ in l4h_S_pos, (Real.exp (-12) / 16 : ℝ) ≤ ∫ q in l4h_S_pos, l4h_weight4 γ q :=
    setIntegral_mono_on (integrableOn_const hfin)
      ((l4h_integrableOn_weight4 γ hγ0 hγ1).mono_set l4h_S_pos_subset_D4)
      l4h_measurableSet_S_pos hlow
  have hmono2 : ∫ q in l4h_S_pos, l4h_weight4 γ q ≤ ∫ q in l4h_D4, l4h_weight4 γ q := by
    refine setIntegral_mono_set (l4h_integrableOn_weight4 γ hγ0 hγ1) ?_
      (Filter.Eventually.of_forall l4h_S_pos_subset_D4)
    filter_upwards [ae_restrict_mem l4h_measurableSet_D4] with q hq
    have hx0 : 0 ≤ q.1.1 := hq.1.1
    have hx1 : 0 ≤ q.1.2 := hq.1.2
    have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
    have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
    have h1a : 0 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
    have h1b : 0 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
    have h2a : 0 ≤ q.1.2 + γ * (1 - q.2.1) := by nlinarith
    have h2b : 0 ≤ q.1.2 + γ * (1 - q.2.2) := by nlinarith
    unfold l4h_weight4 l4h_pref l4h_prodW
    positivity
  have hc : (∫ _ in l4h_S_pos, (Real.exp (-12) / 16 : ℝ)) =
      (volume l4h_S_pos).toReal * (Real.exp (-12) / 16) := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul]
  have hpos_c : 0 < (volume l4h_S_pos).toReal * (Real.exp (-12) / 16) := by positivity
  linarith

private lemma l4h_Z_le (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∫ q in l4h_D4, l4h_weight4 γ q) ≤ 4225 * (∫ q in l4h_D4, l4h_dom4 q) := by
  have h1 : (∫ q in l4h_D4, l4h_weight4 γ q) ≤ ∫ q in l4h_D4, 4225 * l4h_dom4 q := by
    refine setIntegral_mono_on (l4h_integrableOn_weight4 γ hγ0 hγ1)
      (l4h_integrableOn_dom4.const_mul 4225) l4h_measurableSet_D4 ?_
    intro q hq
    exact le_trans (le_abs_self _) (l4h_weight4_bound γ hγ0 hγ1 q hq)
  rwa [integral_const_mul] at h1

private lemma l4h_log_integral (γ : ℝ) (hγ0 : 0 < γ) :
    (∫ x in Set.Icc (0 : ℝ) 1, (γ + x)⁻¹) = Real.log ((γ + 1) / γ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => Real.log (γ + t)) (γ + x)⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hpos : γ + x ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun t => γ + t) 1 x := by
      have h__ := ((hasDerivAt_const x γ).add (hasDerivAt_id x)).congr_deriv (zero_add 1)
      exact h__.congr_of_eventuallyEq (f₁ := fun t : ℝ => γ + t)
        (Filter.Eventually.of_forall fun y => (Pi.add_apply (fun _ : ℝ => γ) id y).symm)
    have h2 := (Real.hasDerivAt_log hpos).comp x h1
    refine (h2.congr_of_eventuallyEq (f₁ := fun t => Real.log (γ + t))
      (Filter.Eventually.of_forall fun y => rfl)).congr_deriv ?_
    simp
  have hint : IntervalIntegrable (fun x => (γ + x)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine ContinuousOn.inv₀ (by fun_prop) ?_
    intro x hx; linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  rw [add_zero, ← Real.log_div (by linarith) (ne_of_gt hγ0)]

private lemma l4h_L_lower (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (3 * Real.exp (-12) / 2048) * Real.log ((γ + 1) / γ) ≤ ∫ q in l4h_D4, l4h_lInt4 γ q := by
  have hlow : ∀ q ∈ l4h_S_log, (3 * Real.exp (-12) / 128) * (γ + q.1.1)⁻¹ ≤ l4h_lInt4 γ q := by
    intro q hq
    rcases hq with ⟨⟨hx0, hx1⟩, ⟨hu0, hu1⟩⟩
    simp only [Set.mem_Icc] at hx0 hx1 hu0 hu1
    unfold l4h_lInt4 l4h_pref
    have hexp : Real.exp (-12) ≤ Real.exp (-2 * (q.1.1 + q.1.2)) * Real.exp (-2 * γ * (q.2.1 + q.2.2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hdx : 1 ≤ (q.1.1 - q.1.2) ^ 2 := by nlinarith
    have hdu : (1 : ℝ) / 16 ≤ (q.2.1 - q.2.2) ^ 2 := by nlinarith
    have huu : (3 : ℝ) / 16 ≤ q.2.1 * q.2.2 := by nlinarith
    have hx1p : 4 ≤ (q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)) := by nlinarith [mul_nonneg (le_of_lt hγ0) (show (0:ℝ) ≤ 1 - q.2.1 by linarith [hu0.2]), mul_nonneg (le_of_lt hγ0) (show (0:ℝ) ≤ 1 - q.2.2 by linarith [hu1.2]), mul_nonneg (mul_nonneg (le_of_lt hγ0) (show (0:ℝ) ≤ 1 - q.2.1 by linarith [hu0.2])) (mul_nonneg (le_of_lt hγ0) (show (0:ℝ) ≤ 1 - q.2.2 by linarith [hu1.2]))]
    have hterm2 : 0 ≤ ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ := by
      have : 0 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
      have : 0 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
      have : 0 < γ + q.1.2 := by linarith
      positivity
    have hsum : 4 * (γ + q.1.1)⁻¹ ≤
        ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
          ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ := by
      have : 0 < γ + q.1.1 := by linarith
      have : 4 * (γ + q.1.1)⁻¹ ≤
          ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ :=
        mul_le_mul_of_nonneg_right hx1p (by positivity)
      linarith
    have hre :
        Real.exp (-2 * (q.1.1 + q.1.2)) * (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 *
          Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹ *
          (((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
            ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹) =
        ((Real.exp (-2 * (q.1.1 + q.1.2)) * Real.exp (-2 * γ * (q.2.1 + q.2.2))) *
          ((q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹)) *
          (((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
            ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹) := by ring
    rw [hre]
    have hm1a : (1 : ℝ) / 16 ≤ (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 := by nlinarith
    have hm1b : (3 : ℝ) / 512 ≤
        (q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹ := by nlinarith
    have hm1 : Real.exp (-12) * ((3 : ℝ) / 512) ≤
        (Real.exp (-2 * (q.1.1 + q.1.2)) * Real.exp (-2 * γ * (q.2.1 + q.2.2))) *
          ((q.1.1 - q.1.2) ^ 2 * (q.2.1 - q.2.2) ^ 2 * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹) :=
      mul_le_mul hexp hm1b (by norm_num) (by positivity)
    have hinv_nn : 0 ≤ 4 * (γ + q.1.1)⁻¹ := by
      have : 0 < γ + q.1.1 := by linarith
      positivity
    have hm2 := mul_le_mul hm1 hsum hinv_nn (by positivity)
    linarith
  have hbox :
      (∫ q in l4h_S_log, (γ + q.1.1)⁻¹) = (1 / 16 : ℝ) * Real.log ((γ + 1) / γ) := by
    unfold l4h_S_log
    have h1 : (∫ q in (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 3) ×ˢ
          (Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 2) ×ˢ Set.Icc ((3 : ℝ) / 4) 1),
          (γ + q.1.1)⁻¹) =
        (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 3, (γ + p.1)⁻¹) *
          (∫ _ in Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 2) ×ˢ Set.Icc ((3 : ℝ) / 4) 1, (1 : ℝ)) := by
      have h__ := setIntegral_prod_mul (μ := volume) (ν := volume) (f := fun p : ℝ × ℝ => (γ + p.1)⁻¹)
          (g := fun _ : ℝ × ℝ => (1 : ℝ))
          (s := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 3)
          (t := Set.Icc ((1 : ℝ) / 4) ((1 : ℝ) / 2) ×ˢ Set.Icc ((3 : ℝ) / 4) 1)
      simp only [mul_one] at h__ ⊢
      rw [Measure.volume_eq_prod]
      convert h__ using 3
    have h2 : (∫ p in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (2 : ℝ) 3, (γ + p.1)⁻¹) =
        (∫ x in Set.Icc (0 : ℝ) 1, (γ + x)⁻¹) * (∫ _ in Set.Icc (2 : ℝ) 3, (1 : ℝ)) := by
      have h__ := setIntegral_prod_mul (μ := volume) (ν := volume) (f := fun x : ℝ => (γ + x)⁻¹)
          (g := fun _ : ℝ => (1 : ℝ)) (s := Set.Icc (0 : ℝ) 1) (t := Set.Icc (2 : ℝ) 3)
      simp only [mul_one] at h__ ⊢
      rw [Measure.volume_eq_prod]
      exact h__
    rw [h1, h2, l4h_log_integral γ hγ0]
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def, Measure.real_def,
      Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
    ring
  have hint_box : IntegrableOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (3 * Real.exp (-12) / 128) * (γ + q.1.1)⁻¹)
      l4h_S_log volume := by
    refine ContinuousOn.integrableOn_compact ?_ ?_
    · unfold l4h_S_log
      exact (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro q hq; have : 0 ≤ q.1.1 := hq.1.1.1; linarith
  have hmono1 :
      (∫ q in l4h_S_log, (3 * Real.exp (-12) / 128) * (γ + q.1.1)⁻¹) ≤
        ∫ q in l4h_S_log, l4h_lInt4 γ q :=
    setIntegral_mono_on hint_box
      ((l4h_integrableOn_lInt4 γ hγ0 hγ1).mono_set l4h_S_log_subset_D4)
      l4h_measurableSet_S_log hlow
  have hmono2 : ∫ q in l4h_S_log, l4h_lInt4 γ q ≤ ∫ q in l4h_D4, l4h_lInt4 γ q := by
    refine setIntegral_mono_set (l4h_integrableOn_lInt4 γ hγ0 hγ1) ?_
      (Filter.Eventually.of_forall l4h_S_log_subset_D4)
    filter_upwards [ae_restrict_mem l4h_measurableSet_D4] with q hq
    have hx0 : 0 ≤ q.1.1 := hq.1.1
    have hx1 : 0 ≤ q.1.2 := hq.1.2
    have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
    have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
    have h1a : 0 ≤ q.1.2 + γ * (1 - q.2.1) := by nlinarith
    have h1b : 0 ≤ q.1.2 + γ * (1 - q.2.2) := by nlinarith
    have h2a : 0 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
    have h2b : 0 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
    have h5 : 0 < γ + q.1.1 := by linarith
    have h6 : 0 < γ + q.1.2 := by linarith
    unfold l4h_lInt4 l4h_pref
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ (Real.exp_pos _).le) (mul_nonneg hu0.1 hu1.1)) (by norm_num)) ?_
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)
    · exact add_nonneg (mul_nonneg (mul_nonneg h1a h1b) (inv_nonneg.mpr h5.le)) (mul_nonneg (mul_nonneg h2a h2b) (inv_nonneg.mpr h6.le))
  rw [integral_const_mul, hbox] at hmono1
  linarith

private lemma l4h_integrableOn_inv_sqrt_exp :
    IntegrableOn (fun x : ℝ => (Real.sqrt x)⁻¹ * Real.exp (-x)) (Set.Ioi 0) volume := by
  have hsplit : (Set.Ioi (0 : ℝ)) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h1 : x ≤ 1; exact Or.inl ⟨hx, h1⟩; exact Or.inr (lt_of_not_ge h1)
    · rintro (⟨hx, _⟩ | hx); exact hx; linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hrpow : IntegrableOn (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 1) volume := by
      have h := intervalIntegral.intervalIntegrable_rpow' (r := -(1 : ℝ) / 2) (by norm_num) (a := 0) (b := 1)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    refine hrpow.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      refine ContinuousOn.mul ?_ (by fun_prop)
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro x hx; exact ne_of_gt (Real.sqrt_pos.mpr hx.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
      have hsq : (Real.sqrt x)⁻¹ = x ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hx.1)]; ring_nf
      rw [← hsq]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg x)) he
  · have hexp : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 1) volume := by
      simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (1 : ℝ)
    refine hexp.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ (by fun_prop)
      refine ContinuousOn.inv₀ (by fun_prop) ?_
      intro x hx; have hx1 : 1 < x := hx; exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : 1 ≤ Real.sqrt x := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt hx)
      have hi : (Real.sqrt x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      exact mul_le_of_le_one_left (le_of_lt (Real.exp_pos (-x))) hi

private lemma l4h_L_upper :
    ∃ CL : ℝ, 0 ≤ CL ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        (∫ q in l4h_D4, l4h_lInt4 γ q) ≤ CL / Real.sqrt γ := by
  let gA : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q => ((Real.sqrt q.1.1)⁻¹ * Real.exp (-q.1.1)) * Real.exp (-q.1.2)
  let gB : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q => Real.exp (-q.1.1) * ((Real.sqrt q.1.2)⁻¹ * Real.exp (-q.1.2))
  have hexp_Ioi : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
  have hu1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 1) volume :=
    integrableOn_const (by simp)
  have hu : IntegrableOn (fun _ : ℝ × ℝ => (1 : ℝ)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) volume := by
    have h__ := l4h_integrableOn_mul_prod hu1 hu1
    rw [Measure.volume_eq_prod]
    convert h__ using 1
    · funext p; ring
  have hgA : IntegrableOn gA l4h_D4_open volume := by
    have hx := l4h_integrableOn_mul_prod l4h_integrableOn_inv_sqrt_exp hexp_Ioi
    have hprod := l4h_integrableOn_mul_prod hx hu
    rw [Measure.volume_eq_prod]
    convert hprod using 1
    · funext q; simp [gA]
    · rfl
  have hgB : IntegrableOn gB l4h_D4_open volume := by
    have hx := l4h_integrableOn_mul_prod hexp_Ioi l4h_integrableOn_inv_sqrt_exp
    have hprod := l4h_integrableOn_mul_prod hx hu
    rw [Measure.volume_eq_prod]
    convert hprod using 1
    · funext q; simp [gB]
    · rfl
  refine ⟨4225 * (∫ q in l4h_D4_open, (gA q + gB q)), ?_, ?_⟩
  · have : 0 ≤ ∫ q in l4h_D4_open, (gA q + gB q) :=
      setIntegral_nonneg l4h_measurableSet_D4_open (fun q _ => by dsimp [gA, gB]; positivity)
    positivity
  · intro γ hγ0 hγ1
    rw [← setIntegral_congr_set l4h_D4_open_ae_eq]
    have hpt : ∀ q ∈ l4h_D4_open,
        l4h_lInt4 γ q ≤ (4225 / Real.sqrt γ) * (gA q + gB q) := by
      intro q hq
      have hx0 : 0 < q.1.1 := hq.1.1
      have hx1 : 0 < q.1.2 := hq.1.2
      have hu0 : 0 ≤ q.2.1 ∧ q.2.1 ≤ 1 := hq.2.1
      have hu1 : 0 ≤ q.2.2 ∧ q.2.2 ≤ 1 := hq.2.2
      have hqD : q ∈ l4h_D4 := ⟨⟨le_of_lt hx0, le_of_lt hx1⟩, ⟨hu0, hu1⟩⟩
      have ham0 : (γ + q.1.1)⁻¹ ≤ (2 * Real.sqrt γ)⁻¹ * (Real.sqrt q.1.1)⁻¹ := by
        have hsq : 0 ≤ (Real.sqrt γ - Real.sqrt q.1.1) ^ 2 := sq_nonneg _
        have hle : 2 * Real.sqrt γ * Real.sqrt q.1.1 ≤ γ + q.1.1 := by
          have : (Real.sqrt γ - Real.sqrt q.1.1) ^ 2 =
              γ + q.1.1 - 2 * Real.sqrt γ * Real.sqrt q.1.1 := by
            nlinarith [Real.sq_sqrt (le_of_lt hγ0), Real.sq_sqrt (le_of_lt hx0)]
          linarith
        have hp : 0 < 2 * Real.sqrt γ * Real.sqrt q.1.1 := by positivity
        have hi := inv_anti₀ hp hle
        rw [mul_inv] at hi
        exact hi
      have ham1 : (γ + q.1.2)⁻¹ ≤ (2 * Real.sqrt γ)⁻¹ * (Real.sqrt q.1.2)⁻¹ := by
        have hsq : 0 ≤ (Real.sqrt γ - Real.sqrt q.1.2) ^ 2 := sq_nonneg _
        have hle : 2 * Real.sqrt γ * Real.sqrt q.1.2 ≤ γ + q.1.2 := by
          have : (Real.sqrt γ - Real.sqrt q.1.2) ^ 2 =
              γ + q.1.2 - 2 * Real.sqrt γ * Real.sqrt q.1.2 := by
            nlinarith [Real.sq_sqrt (le_of_lt hγ0), Real.sq_sqrt (le_of_lt hx1)]
          linarith
        have hp : 0 < 2 * Real.sqrt γ * Real.sqrt q.1.2 := by positivity
        have hi := inv_anti₀ hp hle
        rw [mul_inv] at hi
        exact hi
      have he : Real.exp (-2 * γ * (q.2.1 + q.2.2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have huu : q.2.1 * q.2.2 ≤ 1 := by nlinarith
      have h1a : 0 ≤ q.1.1 + γ * (1 - q.2.1) := by nlinarith
      have h1b : 0 ≤ q.1.1 + γ * (1 - q.2.2) := by nlinarith
      have h2a : 0 ≤ q.1.2 + γ * (1 - q.2.1) := by nlinarith
      have h2b : 0 ≤ q.1.2 + γ * (1 - q.2.2) := by nlinarith
      have hb1 : (q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2)) ≤ (1 + q.1.2) ^ 2 := by
        have := mul_le_mul (by nlinarith : q.1.2 + γ * (1 - q.2.1) ≤ 1 + q.1.2)
          (by nlinarith : q.1.2 + γ * (1 - q.2.2) ≤ 1 + q.1.2) h2b (by linarith)
        nlinarith
      have hb0 : (q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2)) ≤ (1 + q.1.1) ^ 2 := by
        have := mul_le_mul (by nlinarith : q.1.1 + γ * (1 - q.2.1) ≤ 1 + q.1.1)
          (by nlinarith : q.1.1 + γ * (1 - q.2.2) ≤ 1 + q.1.1) h1b (by linarith)
        nlinarith
      have hpm := l4h_pref_mul_bound q hqD
      have hpref_nn : 0 ≤ l4h_pref q := by unfold l4h_pref; positivity
      have hfac : Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2) ≤ 1 := by
        have := mul_le_mul he huu (mul_nonneg hu0.1 hu1.1) (by norm_num); linarith
      have h5 : 0 < γ + q.1.1 := by linarith
      have h6 : 0 < γ + q.1.2 := by linarith
      have hsum :
          ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
            ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ ≤
            ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) *
              ((2 * Real.sqrt γ)⁻¹ * ((Real.sqrt q.1.1)⁻¹ + (Real.sqrt q.1.2)⁻¹)) := by
        have ht1 : ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ ≤
            (1 + q.1.2) ^ 2 * ((2 * Real.sqrt γ)⁻¹ * (Real.sqrt q.1.1)⁻¹) :=
          mul_le_mul hb1 ham0 (inv_nonneg.mpr (le_of_lt h5)) (sq_nonneg _)
        have ht2 : ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ ≤
            (1 + q.1.1) ^ 2 * ((2 * Real.sqrt γ)⁻¹ * (Real.sqrt q.1.2)⁻¹) :=
          mul_le_mul hb0 ham1 (inv_nonneg.mpr (le_of_lt h6)) (sq_nonneg _)
        have ha : 1 ≤ (1 + q.1.1) ^ 2 := by nlinarith
        have hb : 1 ≤ (1 + q.1.2) ^ 2 := by nlinarith
        have h1 : (1 + q.1.2) ^ 2 ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
          have := mul_le_mul_of_nonneg_right ha (sq_nonneg (1 + q.1.2)); linarith
        have h2 : (1 + q.1.1) ^ 2 ≤ (1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hb (sq_nonneg (1 + q.1.1)); linarith
        have hp1 : 0 ≤ (2 * Real.sqrt γ)⁻¹ * (Real.sqrt q.1.1)⁻¹ := by positivity
        have hp2 : 0 ≤ (2 * Real.sqrt γ)⁻¹ * (Real.sqrt q.1.2)⁻¹ := by positivity
        have hm1 := mul_le_mul_of_nonneg_right h1 hp1
        have hm2 := mul_le_mul_of_nonneg_right h2 hp2
        linarith
      unfold l4h_lInt4
      have hnn_sum : 0 ≤ ((q.1.2 + γ * (1 - q.2.1)) * (q.1.2 + γ * (1 - q.2.2))) * (γ + q.1.1)⁻¹ +
          ((q.1.1 + γ * (1 - q.2.1)) * (q.1.1 + γ * (1 - q.2.2))) * (γ + q.1.2)⁻¹ :=
        add_nonneg (mul_nonneg (mul_nonneg h2a h2b) (inv_nonneg.mpr (le_of_lt h5)))
          (mul_nonneg (mul_nonneg h1a h1b) (inv_nonneg.mpr (le_of_lt h6)))
      have hfac_pref : l4h_pref q * Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2) * (2 : ℝ)⁻¹ ≤
          l4h_pref q * (2 : ℝ)⁻¹ := by
        have : l4h_pref q * (Real.exp (-2 * γ * (q.2.1 + q.2.2)) * (q.2.1 * q.2.2)) ≤ l4h_pref q * 1 :=
          mul_le_mul_of_nonneg_left hfac hpref_nn
        linarith
      have hstep1 := mul_le_mul hfac_pref hsum hnn_sum (by positivity)
      have hinv_le : (2 : ℝ)⁻¹ * (2 * Real.sqrt γ)⁻¹ ≤ (Real.sqrt γ)⁻¹ := by
        rw [mul_inv]
        have hs : 0 ≤ (Real.sqrt γ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg γ)
        have hle1 : (2⁻¹ * 2⁻¹ : ℝ) * (Real.sqrt γ)⁻¹ ≤ 1 * (Real.sqrt γ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by norm_num) hs
        linarith
      have hsr : 0 ≤ (Real.sqrt q.1.1)⁻¹ + (Real.sqrt q.1.2)⁻¹ := by positivity
      have hmul1 := mul_le_mul_of_nonneg_right hinv_le hsr
      have hstep2 := mul_le_mul hpm hmul1 (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by norm_num)) (inv_nonneg.mpr (by positivity))) hsr) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4225) (by unfold l4h_dom4; exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      have heq1 :
          l4h_pref q * (2 : ℝ)⁻¹ * (((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) *
              ((2 * Real.sqrt γ)⁻¹ * ((Real.sqrt q.1.1)⁻¹ + (Real.sqrt q.1.2)⁻¹))) =
            l4h_pref q * ((1 + q.1.1) ^ 2 * (1 + q.1.2) ^ 2) *
              ((2 : ℝ)⁻¹ * (2 * Real.sqrt γ)⁻¹ * ((Real.sqrt q.1.1)⁻¹ + (Real.sqrt q.1.2)⁻¹)) := by ring
      have heq2 :
          (4225 * l4h_dom4 q) * ((Real.sqrt γ)⁻¹ * ((Real.sqrt q.1.1)⁻¹ + (Real.sqrt q.1.2)⁻¹)) =
            (4225 / Real.sqrt γ) * (gA q + gB q) := by
        unfold l4h_dom4; dsimp [gA, gB]; rw [div_eq_mul_inv]; ring
      linarith
    have hint_l : IntegrableOn (l4h_lInt4 γ) l4h_D4_open volume :=
      (integrableOn_congr_set_ae l4h_D4_open_ae_eq).mpr (l4h_integrableOn_lInt4 γ hγ0 hγ1)
    have hmono := setIntegral_mono_on hint_l ((hgA.add hgB).const_mul (4225 / Real.sqrt γ))
      l4h_measurableSet_D4_open hpt
    rw [integral_const_mul] at hmono
    calc
      (∫ q in l4h_D4_open, l4h_lInt4 γ q)
        ≤ (4225 / Real.sqrt γ) * (∫ q in l4h_D4_open, (gA q + gB q)) := hmono
      _ = 4225 * (∫ q in l4h_D4_open, (gA q + gB q)) / Real.sqrt γ := by ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  obtain ⟨C, δ, hC, hδ, hbound⟩ := htarget 2 1 (by norm_num) (by norm_num)
  obtain ⟨A0, A1, KP, hKP, hA0, hP⟩ := l4h_P_approx
  obtain ⟨B0, B1, KZ, hKZ, hB0, hZ⟩ := l4h_Z_approx
  obtain ⟨CL, hCL, hL_up⟩ := l4h_L_upper
  set m0 : ℝ := NovaesWeakSpectral.spectralMoment 2 1 0
  set m1 : ℝ := -((1 : ℝ) / 2 * NovaesWeakSpectral.spectralMoment 2 2 0)
  set Zmax : ℝ := 4225 * (∫ q in l4h_D4, l4h_dom4 q)
  have hZmax_nn : 0 ≤ Zmax := by
    have : 0 ≤ ∫ q in l4h_D4, l4h_dom4 q :=
      setIntegral_nonneg l4h_measurableSet_D4 (fun q _ => by unfold l4h_dom4; positivity)
    positivity
  have hB0_pos : 0 < B0 := by rw [hB0]; exact l4h_Z_pos 0 le_rfl (by norm_num)
  have hm0_eq : A0 = B0 * m0 := by
    dsimp [m0]
    unfold NovaesWeakSpectral.spectralMoment
    simp only [Nat.cast_ofNat]
    rw [l4h_Z_eq 0, l4h_N1_eq 0, l4h_N1_zero_eq_P0, ← hA0, ← hB0]
    field_simp [ne_of_gt hB0_pos]
  set α : ℝ := A1 - B1 * m0 - B0 * m1
  set K : ℝ := KP + |m0| * KZ + |m1| * (|B1| + KZ)
  have hK_nn : 0 ≤ K := by positivity
  have hkey : ∀ γ : ℝ, 0 < γ → γ < δ → γ ≤ 1 →
      |(α * γ + γ ^ 2 * (∫ q in l4h_D4, l4h_lInt4 γ q))| ≤ (K + C * Zmax) * γ ^ 2 := by
    intro γ hγ0 hγδ hγ1
    have hb := hbound γ hγ0 hγδ
    have hsub :
        NovaesWeakSpectral.spectralMoment 2 1 γ -
          (NovaesWeakSpectral.spectralMoment 2 1 0 -
            ((1 : ℝ) / 2 * NovaesWeakSpectral.spectralMoment 2 2 0 * γ)) =
          NovaesWeakSpectral.spectralMoment 2 1 γ - (m0 + m1 * γ) := by
      dsimp [m0, m1]; ring
    dsimp only [m0] at hb
    norm_num at hb
    rw [hsub] at hb
    set Zg := ∫ q in l4h_D4, l4h_weight4 γ q
    set Pg := ∫ q in l4h_D4, l4h_pInt4 γ q
    set Lg := ∫ q in l4h_D4, l4h_lInt4 γ q
    have hZg_pos : 0 < Zg := l4h_Z_pos γ (le_of_lt hγ0) hγ1
    have hZg_le : Zg ≤ Zmax := l4h_Z_le γ (le_of_lt hγ0) hγ1
    have hmom : NovaesWeakSpectral.spectralMoment 2 1 γ = (Pg + γ ^ 2 * Lg) / Zg := by
      unfold NovaesWeakSpectral.spectralMoment; simp only [Nat.cast_ofNat]
      rw [l4h_Z_eq γ, l4h_N1_eq γ, l4h_N1_decomp γ hγ0 hγ1]
    rw [hmom] at hb
    have hD_le : |(Pg + γ ^ 2 * Lg) - Zg * (m0 + m1 * γ)| ≤ C * Zmax * γ ^ 2 := by
      have h1 : (Pg + γ ^ 2 * Lg) / Zg - (m0 + m1 * γ) =
          ((Pg + γ ^ 2 * Lg) - Zg * (m0 + m1 * γ)) / Zg := by
        field_simp [ne_of_gt hZg_pos]
      rw [h1, abs_div, abs_of_pos hZg_pos, div_le_iff₀ hZg_pos] at hb
      have hmul : C * γ ^ 2 * Zg ≤ C * γ ^ 2 * Zmax :=
        mul_le_mul_of_nonneg_left hZg_le (by positivity)
      linarith
    have hRP := hP γ (le_of_lt hγ0) hγ1
    have hRZ := hZ γ (le_of_lt hγ0) hγ1
    have hR : |((Pg + γ ^ 2 * Lg) - Zg * (m0 + m1 * γ)) - (α * γ + γ ^ 2 * Lg)| ≤ K * γ ^ 2 := by
      have hid :
          ((Pg + γ ^ 2 * Lg) - Zg * (m0 + m1 * γ)) - (α * γ + γ ^ 2 * Lg) =
            (Pg - (A0 + A1 * γ)) - m0 * (Zg - (B0 + B1 * γ)) -
              m1 * γ * (Zg - (B0 + B1 * γ)) - m1 * B1 * γ ^ 2 := by
        dsimp [α]; linarith [hm0_eq]
      rw [hid]
      have ht1 : |m0 * (Zg - (B0 + B1 * γ))| ≤ |m0| * (KZ * γ ^ 2) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hRZ (abs_nonneg _)
      have ht2 : |m1 * γ * (Zg - (B0 + B1 * γ))| ≤ |m1| * (KZ * γ ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos hγ0]
        have h1 : |m1| * γ ≤ |m1| := mul_le_of_le_one_right (abs_nonneg m1) hγ1
        exact mul_le_mul h1 hRZ (abs_nonneg _) (abs_nonneg _)
      have ht3 : |m1 * B1 * γ ^ 2| = |m1| * |B1| * γ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg γ)]
      have htri1 := abs_sub ((Pg - (A0 + A1 * γ)) - m0 * (Zg - (B0 + B1 * γ)) -
          m1 * γ * (Zg - (B0 + B1 * γ))) (m1 * B1 * γ ^ 2)
      have htri2 := abs_sub ((Pg - (A0 + A1 * γ)) - m0 * (Zg - (B0 + B1 * γ)))
          (m1 * γ * (Zg - (B0 + B1 * γ)))
      have htri3 := abs_sub (Pg - (A0 + A1 * γ)) (m0 * (Zg - (B0 + B1 * γ)))
      dsimp [K]
      linarith
    have htri := abs_sub_abs_le_abs_sub
      (α * γ + γ ^ 2 * Lg) ((Pg + γ ^ 2 * Lg) - Zg * (m0 + m1 * γ))
    rw [abs_sub_comm] at htri
    have habs1 : |Zg * (m0 + m1 * γ) - (Pg + γ ^ 2 * Lg)| =
        |Pg + γ ^ 2 * Lg - Zg * (m0 + m1 * γ)| := abs_sub_comm _ _
    have habs2 : |α * γ + γ ^ 2 * Lg - (Pg + γ ^ 2 * Lg - Zg * (m0 + m1 * γ))| =
        |Pg + γ ^ 2 * Lg - Zg * (m0 + m1 * γ) - (α * γ + γ ^ 2 * Lg)| := abs_sub_comm _ _
    rw [habs1, habs2] at htri
    linarith
  by_cases hα : 0 ≤ α
  · set c0 : ℝ := 3 * Real.exp (-12) / 2048
    have hc0 : 0 < c0 := by dsimp [c0]; positivity
    set M : ℝ := (K + C * Zmax + 1) / c0
    set γ : ℝ := min (δ / 2) (min ((1 : ℝ) / 2) (Real.exp (-M)))
    have hγ0 : 0 < γ := by
      dsimp [γ]; exact lt_min (by linarith) (lt_min (by norm_num) (Real.exp_pos _))
    have hγδ : γ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hγ1 : γ ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
    have hγexp : γ ≤ Real.exp (-M) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hlog : M < Real.log ((γ + 1) / γ) := by
      have h1 : Real.exp M < (γ + 1) / γ := by
        have hinv : Real.exp M ≤ γ⁻¹ := by
          have := inv_anti₀ hγ0 hγexp
          rwa [← Real.exp_neg, neg_neg] at this
        have hlt : γ⁻¹ < (γ + 1) / γ := by
          rw [add_div, div_self (ne_of_gt hγ0), one_div]; linarith
        exact lt_of_le_of_lt hinv hlt
      calc
        M = Real.log (Real.exp M) := (Real.log_exp M).symm
        _ < Real.log ((γ + 1) / γ) := Real.log_lt_log (Real.exp_pos M) h1
    have hL : c0 * Real.log ((γ + 1) / γ) ≤ ∫ q in l4h_D4, l4h_lInt4 γ q :=
      l4h_L_lower γ hγ0 hγ1
    have hbig : (K + C * Zmax) * γ ^ 2 < α * γ + γ ^ 2 * (∫ q in l4h_D4, l4h_lInt4 γ q) := by
      have h1 : K + C * Zmax + 1 < c0 * Real.log ((γ + 1) / γ) := by
        have : c0 * M = K + C * Zmax + 1 := by dsimp [M]; field_simp [ne_of_gt hc0]
        nlinarith
      have h2 : K + C * Zmax < ∫ q in l4h_D4, l4h_lInt4 γ q := by linarith
      have h3 : (K + C * Zmax) * γ ^ 2 < γ ^ 2 * (∫ q in l4h_D4, l4h_lInt4 γ q) := by
        have := mul_lt_mul_of_pos_left h2 (sq_pos_of_pos hγ0); linarith
      have h4 : 0 ≤ α * γ := mul_nonneg hα (le_of_lt hγ0)
      linarith
    have hcontra := hkey γ hγ0 hγδ hγ1
    have hpos_val : 0 ≤ α * γ + γ ^ 2 * (∫ q in l4h_D4, l4h_lInt4 γ q) := by
      have : 0 ≤ (K + C * Zmax) * γ ^ 2 := by positivity
      linarith
    rw [abs_of_nonneg hpos_val] at hcontra
    linarith
  · push Not at hα
    set A : ℝ := -α
    have hA : 0 < A := by dsimp [A]; linarith
    set B : ℝ := CL + K + C * Zmax + 1
    have hB : 0 < B := by positivity
    set γ : ℝ := min (δ / 2) (min 1 ((A / (2 * B)) ^ 2))
    have hγ0 : 0 < γ := by
      dsimp [γ]; exact lt_min (by linarith) (lt_min (by norm_num) (sq_pos_of_pos (by positivity)))
    have hγδ : γ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hγ1 : γ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hγsq : γ ≤ (A / (2 * B)) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsr : Real.sqrt γ ≤ A / (2 * B) := by
      have h := Real.sqrt_le_sqrt hγsq
      rwa [Real.sqrt_sq (by positivity)] at h
    have hγ_le_sr : γ ≤ Real.sqrt γ := by
      have hsq : Real.sqrt (γ * γ) ≤ Real.sqrt γ := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_mul_self (le_of_lt hγ0)] at hsq
    have hLup := hL_up γ hγ0 hγ1
    have hLmul : γ ^ 2 * (∫ q in l4h_D4, l4h_lInt4 γ q) ≤ CL * γ * Real.sqrt γ := by
      have h1 := mul_le_mul_of_nonneg_left hLup (sq_nonneg γ)
      have h2 : γ ^ 2 * (CL / Real.sqrt γ) = CL * γ * Real.sqrt γ := by
        have hsrp : Real.sqrt γ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hγ0)
        field_simp [hsrp]
        rw [Real.sq_sqrt (le_of_lt hγ0)]
        ring
      linarith
    have hcontra := hkey γ hγ0 hγδ hγ1
    have hneg_lt : α * γ + γ ^ 2 * (∫ q in l4h_D4, l4h_lInt4 γ q) < -((K + C * Zmax) * γ ^ 2) := by
      have h1 : CL * Real.sqrt γ + (K + C * Zmax) * γ ≤ B * Real.sqrt γ := by
        have hle := mul_le_mul_of_nonneg_left hγ_le_sr (by positivity : 0 ≤ K + C * Zmax)
        dsimp [B]
        nlinarith [Real.sqrt_nonneg γ]
      have h2 : B * Real.sqrt γ ≤ A / 2 := by
        have := mul_le_mul_of_nonneg_left hsr (le_of_lt hB)
        have hsimp : B * (A / (2 * B)) = A / 2 := by field_simp [ne_of_gt hB]
        linarith
      have h3 : CL * γ * Real.sqrt γ + (K + C * Zmax) * γ ^ 2 ≤ (A / 2) * γ := by
        have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt hγ0)
        linarith
      dsimp [A] at h3 hA
      have : 0 < (-α / 2) * γ := by positivity
      linarith
    rw [abs_le] at hcontra
    linarith
