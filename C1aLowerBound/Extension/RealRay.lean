/- Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from M345EndpointBound at 484d092 for real rates and signed functions. -/
module
public import C1aLowerBound.A1.M345EndpointBound
import all C1aLowerBound.A1.M345EndpointBound
@[expose] public section
namespace C1aLower.A1.M345
open MeasureTheory Set Real C1aLower.A1 C1aLower.A1.SineSDPMath
private lemma density_laplace_real (D : NormDensity) {m : ℝ} (hm : 1 ≤ m) :
    laplace (Set.indicator (Set.Ioo 0 ((2 * Real.pi * (m : ℝ)) / 4))
        (fun x => D.h (-1 / 4 + x / (2 * Real.pi * (m : ℝ))) / Real.sqrt (D.Ω * (2 * Real.pi * (m : ℝ))))) 1 +
    laplace (Set.indicator (Set.Ioo 0 ((2 * Real.pi * (m : ℝ)) / 4))
        (fun x => D.h (1 / 4 - x / (2 * Real.pi * (m : ℝ))) / Real.sqrt (D.Ω * (2 * Real.pi * (m : ℝ))))) 1 ≤
      158558 / 100000 := by
  let s : ℝ := 2 * Real.pi * (m : ℝ)
  have hs : 0 < s := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [s]; positivity
  have hOm : 0 < D.Ω := lt_of_lt_of_le zero_lt_one D.Omega_ge_one
  let c : ℝ := Real.sqrt (D.Ω * s)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos hOm hs)
  have hc_sq : c ^ 2 = D.Ω * s := Real.sq_sqrt (le_of_lt (mul_pos hOm hs))
  let P : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (-1 / 4 + x / s) / c)
  let Q : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (1 / 4 - x / s) / c)
  have hP_meas : Measurable P :=
    ((D.hh_meas.comp (measurable_const.add (measurable_id.div_const s))).div_const c).indicator measurableSet_Ioo
  have hQ_meas : Measurable Q :=
    ((D.hh_meas.comp (measurable_const.sub (measurable_id.div_const s))).div_const c).indicator measurableSet_Ioo
  have hP_nonneg : ∀ x, 0 ≤ P x := fun x => Set.indicator_nonneg (fun _ _ => div_nonneg (D.hh0 _) (le_of_lt hc)) x
  have hQ_nonneg : ∀ x, 0 ≤ Q x := fun x => Set.indicator_nonneg (fun _ _ => div_nonneg (D.hh0 _) (le_of_lt hc)) x
  have hP_supp : ∀ x, x ≤ 0 → P x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => not_lt_of_ge hx h.1) _
  have hQ_supp : ∀ x, x ≤ 0 → Q x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun h => not_lt_of_ge hx h.1) _
  have hP_int : Integrable P := by
    have h1 : Integrable (fun u : ℝ => D.h (-1 / 4 + u)) := D.hh_int.comp_add_left (-1 / 4)
    exact ((integrable_comp_div_pos h1 hs).div_const c).indicator measurableSet_Ioo
  have hQ_int : Integrable Q := by
    have h1 : Integrable (fun u : ℝ => D.h (1 / 4 - u)) := D.hh_int.comp_sub_left (1 / 4)
    exact ((integrable_comp_div_pos h1 hs).div_const c).indicator measurableSet_Ioo
  have hP_l2 : MemLp P 2 := by
    have h1 : MemLp (fun u : ℝ => D.h (-1 / 4 + u)) 2 :=
      D.hh_l2.comp_measurePreserving (measurePreserving_add_left volume (-1 / 4))
    have h2 : MemLp (fun x : ℝ => D.h (-1 / 4 + x / s) / c) 2 := by
      convert (memLp_two_comp_div_pos (D.hh_meas.comp (measurable_const.add measurable_id)) h1 hs).const_mul c⁻¹ using 1
      ext x; simp [div_eq_inv_mul]
    exact h2.indicator measurableSet_Ioo
  have hQ_l2 : MemLp Q 2 := by
    have h1 : MemLp (fun u : ℝ => D.h (1 / 4 - u)) 2 :=
      D.hh_l2.comp_measurePreserving (Measure.measurePreserving_sub_left volume (1 / 4))
    have h2 : MemLp (fun x : ℝ => D.h (1 / 4 - x / s) / c) 2 := by
      convert (memLp_two_comp_div_pos (D.hh_meas.comp (measurable_const.sub measurable_id)) h1 hs).const_mul c⁻¹ using 1
      ext x; simp [div_eq_inv_mul]
    exact h2.indicator measurableSet_Ioo
  have hU : ∀ t, conv P t ≤ 1 := by
    intro t
    by_cases ht : 0 < t ∧ t < s / 2
    · let τ : ℝ := -1 / 2 + t / s
      have hτ : τ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have hts0 : 0 < t / s := div_pos ht.1 hs
        have hts1 : t / s < 1 / 2 := (div_lt_iff₀ hs).mpr (by linarith [ht.2])
        dsimp only [τ]; exact ⟨by linarith, by linarith⟩
      have hdom : Integrable (fun x : ℝ => (1 / (D.Ω * s)) * (D.h (τ - (-1 / 4 + x / s)) * D.h (-1 / 4 + x / s))) := by
        have h1 : Integrable (fun u : ℝ => D.h (τ - (-1 / 4 + u)) * D.h (-1 / 4 + u)) :=
          (conv_integrable_mul D.hh_l2 τ).comp_add_left (-1 / 4)
        exact (integrable_comp_div_pos h1 hs).const_mul _
      have hle : conv P t ≤ ∫ x, (1 / (D.Ω * s)) * (D.h (τ - (-1 / 4 + x / s)) * D.h (-1 / 4 + x / s)) := by
        refine integral_mono (conv_integrable_mul hP_l2 t) hdom fun x => ?_
        have harg : τ - (-1 / 4 + x / s) = -1 / 4 + (t - x) / s := by dsimp only [τ]; rw [sub_div]; ring
        rw [harg]
        by_cases hx : x ∈ Set.Ioo 0 (s / 4) ∧ t - x ∈ Set.Ioo 0 (s / 4)
        · simp only [P, Set.indicator_of_mem hx.1, Set.indicator_of_mem hx.2]
          have hceq : D.h (-1 / 4 + (t - x) / s) / c * (D.h (-1 / 4 + x / s) / c) =
              (1 / (D.Ω * s)) * (D.h (-1 / 4 + (t - x) / s) * D.h (-1 / 4 + x / s)) := by
            rw [← hc_sq]; field_simp [ne_of_gt hc]
          exact le_of_eq hceq
        · have hz : P (t - x) * P x = 0 := by
            by_cases h1 : x ∈ Set.Ioo 0 (s / 4)
            · have h2 : t - x ∉ Set.Ioo 0 (s / 4) := fun h => hx ⟨h1, h⟩
              simp [P, Set.indicator_of_notMem h2]
            · simp [P, Set.indicator_of_notMem h1]
          rw [hz]; exact mul_nonneg (by positivity) (mul_nonneg (D.hh0 _) (D.hh0 _))
      have hval : (∫ x, (1 / (D.Ω * s)) * (D.h (τ - (-1 / 4 + x / s)) * D.h (-1 / 4 + x / s))) =
          conv D.h τ / D.Ω := by
        rw [integral_const_mul,
            integral_comp_div_pos (fun u => D.h (τ - (-1 / 4 + u)) * D.h (-1 / 4 + u)) hs,
            integral_add_left_eq_self (fun u => D.h (τ - u) * D.h u) (-1 / 4)]
        unfold conv; field_simp [ne_of_gt hOm, ne_of_gt hs]
      rw [hval] at hle
      exact le_trans hle ((div_le_one hOm).mpr (D.hΩ_bdd τ hτ))
    · have hz : ∀ x, P (t - x) * P x = 0 := by
        intro x
        by_cases hx : x ∈ Set.Ioo 0 (s / 4)
        · have htx : t - x ∉ Set.Ioo 0 (s / 4) := by
            intro htx; exact ht ⟨by linarith [hx.1, htx.1], by linarith [hx.2, htx.2]⟩
          simp [P, Set.indicator_of_notMem htx]
        · simp [P, Set.indicator_of_notMem hx]
      simp [conv, hz]
  have hV : ∀ t, conv Q t ≤ 1 := by
    intro t
    by_cases ht : 0 < t ∧ t < s / 2
    · let τ : ℝ := 1 / 2 - t / s
      have hτ : τ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have hts0 : 0 < t / s := div_pos ht.1 hs
        have hts1 : t / s < 1 / 2 := (div_lt_iff₀ hs).mpr (by linarith [ht.2])
        dsimp only [τ]; exact ⟨by linarith, by linarith⟩
      have hdom : Integrable (fun x : ℝ => (1 / (D.Ω * s)) * (D.h (τ - (1 / 4 - x / s)) * D.h (1 / 4 - x / s))) := by
        have h1 : Integrable (fun u : ℝ => D.h (τ - (1 / 4 - u)) * D.h (1 / 4 - u)) :=
          (conv_integrable_mul D.hh_l2 τ).comp_sub_left (1 / 4)
        exact (integrable_comp_div_pos h1 hs).const_mul _
      have hle : conv Q t ≤ ∫ x, (1 / (D.Ω * s)) * (D.h (τ - (1 / 4 - x / s)) * D.h (1 / 4 - x / s)) := by
        refine integral_mono (conv_integrable_mul hQ_l2 t) hdom fun x => ?_
        have harg : τ - (1 / 4 - x / s) = 1 / 4 - (t - x) / s := by dsimp only [τ]; rw [sub_div]; ring
        rw [harg]
        by_cases hx : x ∈ Set.Ioo 0 (s / 4) ∧ t - x ∈ Set.Ioo 0 (s / 4)
        · simp only [Q, Set.indicator_of_mem hx.1, Set.indicator_of_mem hx.2]
          have hceq : D.h (1 / 4 - (t - x) / s) / c * (D.h (1 / 4 - x / s) / c) =
              (1 / (D.Ω * s)) * (D.h (1 / 4 - (t - x) / s) * D.h (1 / 4 - x / s)) := by
            rw [← hc_sq]; field_simp [ne_of_gt hc]
          exact le_of_eq hceq
        · have hz : Q (t - x) * Q x = 0 := by
            by_cases h1 : x ∈ Set.Ioo 0 (s / 4)
            · have h2 : t - x ∉ Set.Ioo 0 (s / 4) := fun h => hx ⟨h1, h⟩
              simp [Q, Set.indicator_of_notMem h2]
            · simp [Q, Set.indicator_of_notMem h1]
          rw [hz]; exact mul_nonneg (by positivity) (mul_nonneg (D.hh0 _) (D.hh0 _))
      have hval : (∫ x, (1 / (D.Ω * s)) * (D.h (τ - (1 / 4 - x / s)) * D.h (1 / 4 - x / s))) =
          conv D.h τ / D.Ω := by
        rw [integral_const_mul,
            integral_comp_div_pos (fun u => D.h (τ - (1 / 4 - u)) * D.h (1 / 4 - u)) hs,
            integral_sub_left_eq_self (fun u => D.h (τ - u) * D.h u) volume (1 / 4)]
        unfold conv; field_simp [ne_of_gt hOm, ne_of_gt hs]
      rw [hval] at hle
      exact le_trans hle ((div_le_one hOm).mpr (D.hΩ_bdd τ hτ))
    · have hz : ∀ x, Q (t - x) * Q x = 0 := by
        intro x
        by_cases hx : x ∈ Set.Ioo 0 (s / 4)
        · have htx : t - x ∉ Set.Ioo 0 (s / 4) := by
            intro htx; exact ht ⟨by linarith [hx.1, htx.1], by linarith [hx.2, htx.2]⟩
          simp [Q, Set.indicator_of_notMem htx]
        · simp [Q, Set.indicator_of_notMem hx]
      simp [conv, hz]
  have hH : ∀ t, xcorr P Q t ≤ 1 / 2 := by
    intro t
    by_cases ht : -(s / 4) < t ∧ t < s / 4
    · let τ : ℝ := t / s
      have hτ : τ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have h1 : -(1 / 4 : ℝ) < τ := (lt_div_iff₀ hs).mpr (by linarith [ht.1])
        have h2 : τ < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith [ht.2])
        exact ⟨by linarith, by linarith⟩
      let S1 : Set ℝ := Set.Ioo (-1 / 4) 0 ∩ (fun u => τ - u) ⁻¹' Set.Ioo 0 (1 / 4)
      have hS1_meas : MeasurableSet S1 :=
        measurableSet_Ioo.inter (measurableSet_Ioo.preimage (measurable_const.sub measurable_id))
      let f1 : ℝ → ℝ := Set.indicator S1 (fun u => D.h (τ - u) * D.h u)
      have hf1_int : Integrable f1 := (conv_integrable_mul D.hh_l2 τ).indicator hS1_meas
      have hf2_int : Integrable (fun u => f1 (τ - u)) := hf1_int.comp_sub_left τ
      have hpt_PQ : (fun y : ℝ => P y * Q (y - t)) =
          fun y => (1 / (D.Ω * s)) * f1 (-1 / 4 + y / s) := by
        ext y
        have harg : 1 / 4 - (y - t) / s = τ - (-1 / 4 + y / s) := by dsimp only [τ]; rw [sub_div]; ring
        have hmem1 : y ∈ Set.Ioo 0 (s / 4) ↔ -1 / 4 + y / s ∈ Set.Ioo (-1 / 4) 0 := by
          constructor
          · rintro ⟨h1, h2⟩
            have hlt : y / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
            exact ⟨by linarith [div_pos h1 hs], by linarith⟩
          · rintro ⟨h1, h2⟩
            have hy0 : 0 < y / s := by linarith
            have hy1 : y / s < 1 / 4 := by linarith
            have hy2 : y < 1 / 4 * s := (div_lt_iff₀ hs).mp hy1
            exact ⟨(div_pos_iff_of_pos_right hs).mp hy0, by linarith⟩
        have hmem2 : y - t ∈ Set.Ioo 0 (s / 4) ↔ τ - (-1 / 4 + y / s) ∈ Set.Ioo 0 (1 / 4) := by
          rw [← harg]
          constructor
          · rintro ⟨h1, h2⟩
            have hlt : (y - t) / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
            exact ⟨by linarith, by linarith [div_pos h1 hs]⟩
          · rintro ⟨h1, h2⟩
            have hyt0 : 0 < (y - t) / s := by linarith
            have hyt1 : (y - t) / s < 1 / 4 := by linarith
            have hyt2 : y - t < 1 / 4 * s := (div_lt_iff₀ hs).mp hyt1
            exact ⟨(div_pos_iff_of_pos_right hs).mp hyt0, by linarith⟩
        by_cases h1 : y ∈ Set.Ioo 0 (s / 4) ∧ y - t ∈ Set.Ioo 0 (s / 4)
        · have hS : -1 / 4 + y / s ∈ S1 := ⟨hmem1.mp h1.1, hmem2.mp h1.2⟩
          simp only [P, Q, f1, Set.indicator_of_mem h1.1, Set.indicator_of_mem h1.2, Set.indicator_of_mem hS]
          rw [harg, ← hc_sq]; field_simp [ne_of_gt hc]
        · have hS : -1 / 4 + y / s ∉ S1 := fun h => h1 ⟨hmem1.mpr h.1, hmem2.mpr h.2⟩
          have hz : P y * Q (y - t) = 0 := by
            by_cases hy : y ∈ Set.Ioo 0 (s / 4)
            · have hyt : y - t ∉ Set.Ioo 0 (s / 4) := fun h => h1 ⟨hy, h⟩
              simp [P, Q, Set.indicator_of_notMem hyt]
            · simp [P, Q, Set.indicator_of_notMem hy]
          simp [hz, f1, Set.indicator_of_notMem hS]
      have hxcorr_eq : xcorr P Q t = (1 / D.Ω) * ∫ u, f1 u := by
        unfold xcorr
        rw [hpt_PQ, integral_const_mul, integral_comp_div_pos (fun u => f1 (-1 / 4 + u)) hs,
            integral_add_left_eq_self f1 (-1 / 4)]
        field_simp [ne_of_gt hOm, ne_of_gt hs]
      have hsum_le : ∀ u : ℝ, f1 u + f1 (τ - u) ≤ D.h (τ - u) * D.h u := by
        intro u
        by_cases hu1 : u ∈ S1
        · have hu2 : τ - u ∉ S1 := by
            intro h2
            have hlt : τ - u < 0 := h2.1.2
            have hgt : 0 < τ - u := hu1.2.1
            linarith
          simp only [f1, Set.indicator_of_mem hu1, Set.indicator_of_notMem hu2, add_zero, le_rfl]
        · by_cases hu2 : τ - u ∈ S1
          · simp only [f1, Set.indicator_of_notMem hu1, Set.indicator_of_mem hu2, zero_add, sub_sub_cancel,
              mul_comm, le_rfl]
          · simp only [f1, Set.indicator_of_notMem hu1, Set.indicator_of_notMem hu2, add_zero]
            exact mul_nonneg (D.hh0 _) (D.hh0 _)
      have h2int : 2 * ∫ u, f1 u ≤ D.Ω := by
        have hswap : (∫ u, f1 (τ - u)) = ∫ u, f1 u := integral_sub_left_eq_self f1 volume τ
        have hsum_int : Integrable (fun u => f1 u + f1 (τ - u)) := hf1_int.add hf2_int
        have hmono := integral_mono hsum_int (conv_integrable_mul D.hh_l2 τ) hsum_le
        rw [integral_add hf1_int hf2_int, hswap] at hmono
        have hconv : (∫ x, D.h (τ - x) * D.h x) = conv D.h τ := rfl
        exact le_trans (by linarith) (D.hΩ_bdd τ hτ)
      rw [hxcorr_eq]
      rw [one_div_mul_eq_div, div_le_iff₀ hOm]
      linarith
    · have hz : ∀ y, P y * Q (y - t) = 0 := by
        intro y
        by_cases hy : y ∈ Set.Ioo 0 (s / 4)
        · have hyt : y - t ∉ Set.Ioo 0 (s / 4) := by
            intro hyt; exact ht ⟨by linarith [hy.1, hyt.2], by linarith [hy.2, hyt.1]⟩
          simp [P, Q, Set.indicator_of_notMem hyt]
        · simp [P, Q, Set.indicator_of_notMem hy]
      simp [xcorr, hz]
  exact rayPair_sum_le_158558 ⟨P, Q, hP_meas, hQ_meas, hP_nonneg, hQ_nonneg, hP_supp, hQ_supp,
    hP_int, hQ_int, hP_l2, hQ_l2, hU, hV, hH⟩


theorem real_ray (D : NormDensity) {m : ℝ} (hm : 1 ≤ m)
    (F : ℝ → ℝ) (hint_lhs : Integrable fun x => F x * D.h x)
    (hf : ∀ x, |x| ≤ 1/4 → F x ≤ Real.exp (-(2*Real.pi*m)*(1/4-|x|))) :
    ∃ b : ℝ, 0 ≤ b ∧ b^2 = (158558/100000:ℝ)^2 * D.Ω / (2*Real.pi*m) ∧
      (∫ x, F x * D.h x) ≤ b := by
  let s : ℝ := 2 * Real.pi * (m : ℝ)
  have hs : 0 < s := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [s]; positivity
  have hOm : 0 < D.Ω := lt_of_lt_of_le zero_lt_one D.Omega_ge_one
  let c : ℝ := Real.sqrt (D.Ω * s)
  have hc : 0 < c := Real.sqrt_pos.mpr (mul_pos hOm hs)
  have hc_sq : c ^ 2 = D.Ω * s := Real.sq_sqrt (le_of_lt (mul_pos hOm hs))
  let P : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (-1 / 4 + x / s) / c)
  let Q : ℝ → ℝ := Set.indicator (Set.Ioo 0 (s / 4)) (fun x => D.h (1 / 4 - x / s) / c)
  let gL : ℝ → ℝ := Set.indicator (Set.Ioo (-1 / 4) 0) (fun u => Real.exp (-s * (1 / 4 + u)) * D.h u)
  let gR : ℝ → ℝ := Set.indicator (Set.Ioo 0 (1 / 4)) (fun u => Real.exp (-s * (1 / 4 - u)) * D.h u)
  have hlapP : laplace P 1 = (s / c) * ∫ u, gL u := by
    unfold laplace
    have hpt : (fun x : ℝ => P x * Real.exp (-1 * x)) =
        fun x => (1 / c) * gL (-1 / 4 + x / s) := by
      ext x
      have hmem : x ∈ Set.Ioo 0 (s / 4) ↔ -1 / 4 + x / s ∈ Set.Ioo (-1 / 4) 0 := by
        constructor
        · rintro ⟨h1, h2⟩
          have hlt : x / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
          exact ⟨by linarith [div_pos h1 hs], by linarith⟩
        · rintro ⟨h1, h2⟩
          have hx0 : 0 < x / s := by linarith
          have hx1 : x / s < 1 / 4 := by linarith
          have hx2 : x < 1 / 4 * s := (div_lt_iff₀ hs).mp hx1
          exact ⟨(div_pos_iff_of_pos_right hs).mp hx0, by linarith⟩
      by_cases hx : x ∈ Set.Ioo 0 (s / 4)
      · simp only [P, gL, Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
        have harg : -s * (1 / 4 + (-1 / 4 + x / s)) = -1 * x := by field_simp [ne_of_gt hs]; ring
        rw [harg]; ring
      · simp only [P, gL, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx),
          zero_mul, mul_zero]
    rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => gL (-1 / 4 + u)) hs,
        integral_add_left_eq_self gL (-1 / 4)]
    ring
  have hlapQ : laplace Q 1 = (s / c) * ∫ u, gR u := by
    unfold laplace
    have hpt : (fun x : ℝ => Q x * Real.exp (-1 * x)) =
        fun x => (1 / c) * gR (1 / 4 - x / s) := by
      ext x
      have hmem : x ∈ Set.Ioo 0 (s / 4) ↔ 1 / 4 - x / s ∈ Set.Ioo 0 (1 / 4) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hlt : x / s < 1 / 4 := (div_lt_iff₀ hs).mpr (by linarith)
          exact ⟨by linarith, by linarith [div_pos h1 hs]⟩
        · rintro ⟨h1, h2⟩
          have hx0 : 0 < x / s := by linarith
          have hx1 : x / s < 1 / 4 := by linarith
          have hx2 : x < 1 / 4 * s := (div_lt_iff₀ hs).mp hx1
          exact ⟨(div_pos_iff_of_pos_right hs).mp hx0, by linarith⟩
      by_cases hx : x ∈ Set.Ioo 0 (s / 4)
      · simp only [Q, gR, Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mp hx)]
        have harg : -s * (1 / 4 - (1 / 4 - x / s)) = -1 * x := by field_simp [ne_of_gt hs]; ring
        rw [harg]; ring
      · simp only [Q, gR, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.mpr hx),
          zero_mul, mul_zero]
    rw [hpt, integral_const_mul, integral_comp_div_pos (fun u => gR (1 / 4 - u)) hs,
        integral_sub_left_eq_self gR volume (1 / 4)]
    ring
  have hint_gL : Integrable gL := by
    refine D.hh_int.mono'
      (((by fun_prop : Continuous fun u => Real.exp (-s * (1 / 4 + u))).measurable.mul D.hh_meas).indicator
        measurableSet_Ioo).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ioo (-1 / 4) 0
    · simp only [gL, Set.indicator_of_mem hu]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (D.hh0 u))]
      have he : Real.exp (-s * (1 / 4 + u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.1])
      calc Real.exp (-s * (1 / 4 + u)) * D.h u ≤ 1 * D.h u := mul_le_mul_of_nonneg_right he (D.hh0 u)
        _ = D.h u := one_mul _
    · simp only [gL, Set.indicator_of_notMem hu, norm_zero, D.hh0 u]
  have hint_gR : Integrable gR := by
    refine D.hh_int.mono'
      (((by fun_prop : Continuous fun u => Real.exp (-s * (1 / 4 - u))).measurable.mul D.hh_meas).indicator
        measurableSet_Ioo).aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Set.Ioo 0 (1 / 4)
    · simp only [gR, Set.indicator_of_mem hu]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (D.hh0 u))]
      have he : Real.exp (-s * (1 / 4 - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.2])
      calc Real.exp (-s * (1 / 4 - u)) * D.h u ≤ 1 * D.h u := mul_le_mul_of_nonneg_right he (D.hh0 u)
        _ = D.h u := one_mul _
    · simp only [gR, Set.indicator_of_notMem hu, norm_zero, D.hh0 u]
  have hae : ∀ᵐ u ∂volume, F u * D.h u ≤ gL u + gR u := by
    have hfin : volume ({(-1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    have hcomp : ∀ᵐ u ∂volume, u ∉ ({(-1 / 4 : ℝ), (0 : ℝ), (1 / 4 : ℝ)} : Set ℝ) := by
      rw [ae_iff]
      convert hfin using 2
      ext u; simp [or_iff_not_imp_left]
    filter_upwards [hcomp] with u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu
    rcases hu with ⟨hne1, hne2, hne3⟩
    by_cases h1 : 1 / 4 < |u|
    · rw [D.hh_supp u h1, mul_zero]
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_nonneg _) (D.hh0 _)) u)
        (Set.indicator_nonneg (fun _ _ => mul_nonneg (Real.exp_nonneg _) (D.hh0 _)) u)
    · have habs : |u| ≤ 1 / 4 := not_lt.mp h1
      have hlu := (abs_le.mp habs).1
      have hru := (abs_le.mp habs).2
      rcases lt_or_gt_of_ne hne2 with hneg | hpos
      · have hmemL : u ∈ Set.Ioo (-1 / 4) 0 := ⟨lt_of_le_of_ne (by linarith) (Ne.symm hne1), hneg⟩
        have hnotR : u ∉ Set.Ioo 0 (1 / 4) := fun h => not_lt_of_gt hneg h.1
        simp only [gL, gR, Set.indicator_of_mem hmemL, Set.indicator_of_notMem hnotR, add_zero]
        have hpow := hf u habs
        rw [abs_of_neg hneg,sub_neg_eq_add] at hpow
        exact mul_le_mul_of_nonneg_right hpow (D.hh0 u)
      · have hmemR : u ∈ Set.Ioo 0 (1 / 4) := ⟨hpos, lt_of_le_of_ne hru hne3⟩
        have hnotL : u ∉ Set.Ioo (-1 / 4) 0 := fun h => not_lt_of_gt hpos h.2
        simp only [gL, gR, Set.indicator_of_notMem hnotL, Set.indicator_of_mem hmemR, zero_add]
        have hpow := hf u habs
        rw [abs_of_pos hpos] at hpow
        exact mul_le_mul_of_nonneg_right hpow (D.hh0 u)
  have hmono : (∫ x, F x * D.h x) ≤
      (c / s) * (laplace P 1 + laplace Q 1) := by
    have hLR_int : Integrable (fun u => gL u + gR u) := hint_gL.add hint_gR
    have h1 := integral_mono_ae hint_lhs hLR_int hae
    rw [integral_add hint_gL hint_gR] at h1
    have h2 : (∫ u, gL u) + (∫ u, gR u) = (c / s) * (laplace P 1 + laplace Q 1) := by
      rw [hlapP, hlapQ]
      field_simp [ne_of_gt hc, ne_of_gt hs]
    linarith
  have hsum_le : laplace P 1 + laplace Q 1 ≤ 158558 / 100000 := density_laplace_real D hm
  have hbound : (∫ x, F x * D.h x) ≤
      (c / s) * (158558 / 100000) :=
    le_trans hmono (mul_le_mul_of_nonneg_left hsum_le (div_nonneg (le_of_lt hc) (le_of_lt hs)))

  refine ⟨(c/s)*(158558/100000),by positivity,?_,hbound⟩
  rw [mul_pow,div_pow,hc_sq]
  change _ = _ / s
  field_simp
#print axioms real_ray
end C1aLower.A1.M345
