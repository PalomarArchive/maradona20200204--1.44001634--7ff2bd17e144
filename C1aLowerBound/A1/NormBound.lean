/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.Defs

/-!
# Normalized-Density Reduction for `Constant1a.C1a` (`NormBound`)

Self-contained reduction `C1a_ge_of_normalized_bound` reducing `C0 ≤ Constant1a.C1a`
to bounding the autoconvolution of normalized densities `h ≥ 0` supported on `[-1/4, 1/4]`
with `∫ h = 1`, decoupled from legacy proof modules.
-/

@[expose] public section

namespace C1aLower

open MeasureTheory Set Real

private lemma integral_mul_sq_le {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    (∫ x, u x * v x ∂μ) ^ 2 ≤ (∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ) := by
  set A := ∫ x, u x ^ 2 ∂μ
  set B := ∫ x, u x * v x ∂μ
  set C := ∫ x, v x ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg (fun x => sq_nonneg (u x))
  have hquad : ∀ c : ℝ, 0 ≤ c ^ 2 * A - 2 * c * B + C := by
    intro c
    have h0 : 0 ≤ ∫ x, (c * u x - v x) ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
    have h12 : Integrable (fun x => c ^ 2 * u x ^ 2 - 2 * c * (u x * v x)) μ :=
      (hu.const_mul (c ^ 2)).sub (huv.const_mul (2 * c))
    have hpt : (fun x => (c * u x - v x) ^ 2) =
        fun x => (c ^ 2 * u x ^ 2 - 2 * c * (u x * v x)) + v x ^ 2 := by
      ext x; ring
    rw [hpt, integral_add h12 hv, integral_sub (hu.const_mul _) (huv.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hAeq, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    rw [hB0, ← hAeq]; norm_num
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp; ring
    rw [hsimp] at hq
    have hnonneg : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp hq).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hApos))
    linarith

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {u v : ℝ → ℝ}
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hv : Integrable (fun x => v x ^ 2) μ)
    (huv : Integrable (fun x => u x * v x) μ) :
    ∫ x, u x * v x ∂μ ≤ Real.sqrt ((∫ x, u x ^ 2 ∂μ) * (∫ x, v x ^ 2 ∂μ)) :=
  Real.le_sqrt_of_sq_le (integral_mul_sq_le hu hv huv)

private noncomputable def convNB (h : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x, h (t - x) * h x

private lemma convNB_integrable_mul {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    Integrable (fun x => h (t - x) * h x) :=
  (hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hh_l2

private lemma convNB_le_sq {h : ℝ → ℝ} (hh_l2 : MemLp h 2) (t : ℝ) :
    convNB h t ≤ ∫ x, h x ^ 2 := by
  unfold convNB
  have h1 : Integrable (fun x => h (t - x) ^ 2) :=
    (hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_sq
  have h2 : Integrable (fun x => h x ^ 2) := hh_l2.integrable_sq
  have hcs := integral_mul_le_sqrt_mul_sqrt h1 h2 (convNB_integrable_mul hh_l2 t)
  have heq : (∫ x, h (t - x) ^ 2) = ∫ x, h x ^ 2 :=
    integral_sub_left_eq_self (fun x => h x ^ 2) volume t
  rw [heq, ← sq, Real.sqrt_sq (integral_nonneg (fun x => sq_nonneg (h x)))] at hcs
  exact hcs

private lemma C1a_set_bddAboveNB : BddAbove
    {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
      C * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
        sSup {∫ x, f (t - x) * f x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}} := by
  refine ⟨2, fun C hC => ?_⟩
  let f0 : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 : ℝ))
  have hf0_0 : 0 ≤ f0 := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hf0_int : Integrable f0 :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have hf0_sq : (fun x => f0 x ^ 2) = f0 := by
    ext x
    by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
    · simp only [f0, Set.indicator_of_mem hx, one_pow]
    · simp only [f0, Set.indicator_of_notMem hx, zero_pow (by norm_num : 2 ≠ 0)]
  have hf0_l2 : MemLp f0 2 :=
    (memLp_two_iff_integrable_sq (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable).mpr
      (by rw [hf0_sq]; exact hf0_int)
  have hI : (∫ x in (-1 / 4 : ℝ)..(1 / 4), f0 x) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc, Set.inter_self, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
    norm_num
  have hconv_le : ∀ t, (∫ x, f0 (t - x) * f0 x) ≤ 1 / 2 := by
    intro t
    calc (∫ x, f0 (t - x) * f0 x) ≤ ∫ x, f0 x ^ 2 := convNB_le_sq hf0_l2 t
      _ = ∫ x, f0 x := by rw [hf0_sq]
      _ = 1 / 2 := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const,
            Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul, mul_one]
          norm_num
  have hsup_le : sSup {∫ x, f0 (t - x) * f0 x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)} ≤ 1 / 2 := by
    have hne : {∫ x, f0 (t - x) * f0 x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}.Nonempty :=
      ⟨∫ x, f0 (0 - x) * f0 x, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    apply csSup_le hne
    rintro y ⟨t, _, rfl⟩
    exact hconv_le t
  have hC0 := hC hf0_0 hf0_l2
  rw [hI] at hC0
  linarith

lemma C1a_ge_of_normalized_bound {C0 : ℝ} (_hC0_nonneg : 0 ≤ C0)
    (hbound : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x) → (∀ x, 1 / 4 < |x| → h x = 0) →
      MemLp h 2 → Integrable h → (∫ x, h x = 1) →
      ∀ M_sup : ℝ, (∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (∫ x, h (t - x) * h x) ≤ M_sup) → C0 ≤ M_sup) :
    C0 ≤ Constant1a.C1a := by
  unfold Constant1a.C1a
  apply le_csSup C1a_set_bddAboveNB
  intro f hf0 hfl2
  let S_f : Set ℝ := {∫ x, f (t - x) * f x | t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  have hSf_ne : S_f.Nonempty := ⟨∫ x, f (0 - x) * f x, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hSf_bdd : BddAbove S_f := by
    refine ⟨∫ x, f x ^ 2, ?_⟩
    rintro y ⟨t, _, rfl⟩
    exact convNB_le_sq hfl2 t
  have hSf_nonneg : 0 ≤ sSup S_f := by
    have h0 : 0 ≤ ∫ x, f (0 - x) * f x := integral_nonneg (fun x => mul_nonneg (hf0 _) (hf0 _))
    exact h0.trans (le_csSup hSf_bdd ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
  set I := ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) (fun x _ => hf0 x)
  rcases eq_or_lt_of_le hI0 with hIeq | hIpos
  · rw [← hIeq, zero_pow (by norm_num), mul_zero]
    exact hSf_nonneg
  · let g0 := hfl2.aestronglyMeasurable.mk f
    let g : ℝ → ℝ := fun x => max 0 (g0 x)
    have hg_meas : Measurable g :=
      measurable_const.max hfl2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hfg : f =ᵐ[volume] g := by
      filter_upwards [hfl2.aestronglyMeasurable.ae_eq_mk] with x hx
      dsimp only [g, g0]
      rw [← hx]
      exact (max_eq_right (hf0 x)).symm
    have hgl2 : MemLp g 2 := hfl2.ae_eq hfg
    let h : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun x => (1 / I) * g x)
    have hh_meas : Measurable h := ((hg_meas.const_mul (1 / I)).indicator measurableSet_Icc)
    have hh0 : ∀ x, 0 ≤ h x := fun x =>
      Set.indicator_nonneg (fun _ _ => mul_nonneg (by positivity) (le_max_left _ _)) x
    have hh_supp : ∀ x, 1 / 4 < |x| → h x = 0 := by
      intro x hx
      have hn : x ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
        simp only [Set.mem_Icc, not_and, not_le]
        intro _
        rcases le_or_gt 0 x with h1 | h1
        · rwa [abs_of_nonneg h1] at hx
        · rw [abs_of_neg h1] at hx; linarith
      exact Set.indicator_of_notMem hn _
    have hhg_le : ∀ x, h x ≤ (1 / I) * g x := fun x => by
      by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · exact (Set.indicator_of_mem hx _).le
      · rw [show h x = 0 from Set.indicator_of_notMem hx _]
        exact mul_nonneg (by positivity) (le_max_left _ _)
    have hh_l2 : MemLp h 2 :=
      (hgl2.const_mul (1 / I)).mono' hh_meas.aestronglyMeasurable (ae_of_all _ (fun x => by
        rw [Real.norm_of_nonneg (hh0 x)]
        exact hhg_le x))
    have hh_int : Integrable h := by
      let ind : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ => (1 : ℝ))
      have hind_int : Integrable ind :=
        (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
      have hind_add : Integrable (fun x => ind x + h x ^ 2) := hind_int.add hh_l2.integrable_sq
      refine hind_add.mono hh_meas.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (hh0 x)]
      have hsq0 : 0 ≤ h x ^ 2 := sq_nonneg _
      have hind0 : 0 ≤ ind x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
      rw [Real.norm_of_nonneg (add_nonneg hind0 hsq0)]
      by_cases hx : x ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      · have hind_x : ind x = 1 := Set.indicator_of_mem hx _
        rw [hind_x]
        nlinarith [hh0 x]
      · have hx0 : h x = 0 := Set.indicator_of_notMem hx _
        rw [hx0]
        linarith
    have hh_one : ∫ x, h x = 1 := by
      have hg_eq_f : (∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), g x) =
          ∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), f x :=
        setIntegral_congr_ae measurableSet_Icc (by filter_upwards [hfg] with x hx _; exact hx.symm)
      have hg_int_Icc : (∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), g x) = I := by
        rw [hg_eq_f, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      rw [integral_indicator measurableSet_Icc, integral_const_mul, hg_int_Icc]
      field_simp
    have hM_bdd : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), (∫ x, h (t - x) * h x) ≤ sSup S_f / I ^ 2 := by
      intro t ht
      have hfg_sub : (fun x => f (t - x)) =ᵐ[volume] (fun x => g (t - x)) :=
        (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae_eq_comp hfg
      have hint_fg : (∫ x, g (t - x) * g x) = ∫ x, f (t - x) * f x :=
        integral_congr_ae (hfg_sub.mul hfg).symm
      have hpt_le : ∀ x, (I * h (t - x)) * (I * h x) ≤ g (t - x) * g x := by
        intro x
        have h1 : I * h (t - x) ≤ g (t - x) := by
          have := mul_le_mul_of_nonneg_left (hhg_le (t - x)) hI0
          rwa [← mul_assoc, mul_one_div_cancel hIpos.ne', one_mul] at this
        have h2 : I * h x ≤ g x := by
          have := mul_le_mul_of_nonneg_left (hhg_le x) hI0
          rwa [← mul_assoc, mul_one_div_cancel hIpos.ne', one_mul] at this
        exact mul_le_mul h1 h2 (mul_nonneg hI0 (hh0 x)) (le_max_left _ _)
      have hint_h : Integrable (fun x => (I * h (t - x)) * (I * h x)) := by
        have : (fun x => (I * h (t - x)) * (I * h x)) = fun x => I ^ 2 * (h (t - x) * h x) := by
          ext x; ring
        rw [this]
        exact (convNB_integrable_mul hh_l2 t).const_mul _
      have hint_g : Integrable (fun x => g (t - x) * g x) := convNB_integrable_mul hgl2 t
      have hconv_mul : I ^ 2 * (∫ x, h (t - x) * h x) ≤ sSup S_f := by
        calc I ^ 2 * (∫ x, h (t - x) * h x)
            = ∫ x, (I * h (t - x)) * (I * h x) := by
                rw [← integral_const_mul]; congr 1; ext x; ring
          _ ≤ ∫ x, g (t - x) * g x := integral_mono hint_h hint_g hpt_le
          _ = ∫ x, f (t - x) * f x := hint_fg
          _ ≤ sSup S_f := le_csSup hSf_bdd ⟨t, ht, rfl⟩
      exact (le_div_iff₀ (sq_pos_of_pos hIpos)).mpr (by linarith)
    have hC0_le := hbound h hh_meas hh0 hh_supp hh_l2 hh_int hh_one (sSup S_f / I ^ 2) hM_bdd
    exact (le_div_iff₀ (sq_pos_of_pos hIpos)).mp hC0_le

end C1aLower
