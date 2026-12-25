/- Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from emitEndpoint_sound and runEndpoints_sound at 484d092.
The estimate now tracks the gain of every emitter. -/
module
public import C1aLowerBound.Extension.Rates

@[expose] public section

namespace C1aLower.A1.M345.Edge
open C1aLower.A1.SineSDPMath
def itemGain (i w : Nat) : Int :=
  match getEpSpec i with
  | some e => w * (e.R-limit i)
  | none => 0
def totalGain (l : List (Nat × Nat)) := (l.map fun (i,w) => itemGain i w).sum
lemma emit_gain {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    {i : Nat} {ep : EndpointSpec} (hsp : getEpSpec i = some ep)
    (w : Nat) {st : Acc} (hwf : st.WF) :
    (emitEndpoint ep w st).WF ∧ evalAcc (varVal D) st + 200*(itemGain i w:ℝ) ≤
      evalAcc (varVal D) (emitEndpoint ep w st) := by
  have hchk := getEpSpec_ok hsp
  rw [itemGain,hsp]
  unfold emitEndpoint
  split_ifs with hw
  · have hw' := beq_iff_eq.mp hw
    simp [hw',hwf]
  · have hlen : ep.coeffs.length ≤ 209 := by
      unfold checkEndpointSpec at hchk
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hchk
      exact hchk.1.1.1.2
    refine ⟨emitEndpointLoop_wf _ 0 ep.coeffs _ (addConst_wf hwf _), ?_⟩
    rw [emitEndpointLoop_sound D _ 0 ep.coeffs _ (addConst_wf hwf _) (by omega),evalAcc_addConst]
    have hn := limits hsp D hΩ
    simp only [Nat.zero_add]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) w)]
theorem gain_bound {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    {eps : List (Nat × Nat)} {st : Acc} (h : runEndpoints eps = some st) :
    200*(totalGain eps:ℝ) ≤ evalAcc (varVal D) st := by
  have go : ∀ (xs : List (Nat × Nat)) (acc out : Acc), acc.WF →
      foldOpt (fun st (i,w) => do let spec ← getEpSpec i; some (emitEndpoint spec w st)) xs acc = some out →
      evalAcc (varVal D) acc + 200*(totalGain xs:ℝ) ≤ evalAcc (varVal D) out := by
    intro xs; induction xs with
    | nil =>
      intro acc out _ he
      simp [foldOpt] at he
      subst out
      simp [totalGain]
    | cons x rest ih =>
      intro acc out hwf he
      rcases x with ⟨i,w⟩
      simp only [foldOpt] at he
      cases hs : getEpSpec i with
      | none => simp [hs] at he
      | some spec =>
        simp only [hs] at he
        obtain ⟨hw,hstep⟩ := emit_gain hΩ hs w hwf
        have hrest := ih _ _ hw he
        have ht : totalGain ((i,w)::rest) = itemGain i w + totalGain rest := by
          simp [totalGain]
        rw [ht,Int.cast_add]
        linarith only [hrest,hstep]
  simpa [evalAcc,evalTrieGo] using go eps (.empty,0) st empty_acc_wf h
#print axioms gain_bound
end C1aLower.A1.M345.Edge
