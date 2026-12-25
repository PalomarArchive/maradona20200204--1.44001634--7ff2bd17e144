/- Adapted from Pavel Akhtyamov, M345Endpoint, 484d092, Apache-2.0. -/
module
public import C1aLowerBound.A1.M345Endpoint
import all C1aLowerBound.A1.M345Endpoint
@[expose] public section
namespace C1aLower.A1.M345
open MeasureTheory Set Real C1aLower.A1 C1aLower.A1.SineSDPMath
noncomputable def edgeValue (ep : EndpointSpec) (x : ℝ) :=
  ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)
lemma edge_minor {ep : EndpointSpec} (h : checkEndpointSpec ep = true)
    {x : ℝ} (hx : |x| ≤ 1/4) :
    edgeValue ep x ≤ 100000000*(1-Real.cos (2*Real.pi*x))^ep.m := by
  simpa only [edgeValue,BSCALE2,Int.cast_ofNat] using checkEndpointSpec_pointwise h hx
lemma edge_integral (D : NormDensity) (ep : EndpointSpec) :
    Integrable (fun x => edgeValue ep x * D.h x) ∧
    (∫ x, edgeValue ep x * D.h x) =
      ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * aMom D.h i := by
  have hint_c : Integrable (fun x => (∑ i ∈ Finset.range ep.coeffs.length,
      ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) := by
    have hpt : (fun x => (∑ i ∈ Finset.range ep.coeffs.length,
        ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) =
        fun x => ∑ i ∈ Finset.range ep.coeffs.length,
          ((ep.coeffs.getD i 0 : Int) : ℝ) * (D.h x * Real.cos (2 * Real.pi * (i : ℝ) * x)) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpt]
    exact integrable_finsetSum _ fun i _ => (D.h_mul_cos_integrable i).const_mul _

  have hlhs_eq : (∫ x, (∑ i ∈ Finset.range ep.coeffs.length,
      ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) =
      ∑ i ∈ Finset.range ep.coeffs.length, ((ep.coeffs.getD i 0 : Int) : ℝ) * aMom D.h i := by
    have hpt : (fun x => (∑ i ∈ Finset.range ep.coeffs.length,
        ((ep.coeffs.getD i 0 : Int) : ℝ) * Real.cos (2 * Real.pi * (i : ℝ) * x)) * D.h x) =
        fun x => ∑ i ∈ Finset.range ep.coeffs.length,
          ((ep.coeffs.getD i 0 : Int) : ℝ) * (D.h x * Real.cos (2 * Real.pi * (i : ℝ) * x)) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpt, integral_finsetSum _ fun i _ => (D.h_mul_cos_integrable i).const_mul _]
    refine Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; rfl

  exact ⟨hint_c,hlhs_eq⟩
end C1aLower.A1.M345
