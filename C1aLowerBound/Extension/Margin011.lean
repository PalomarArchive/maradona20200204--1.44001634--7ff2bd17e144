module
public import C1aLowerBound.Extension.Close011
public import C1aLowerBound.Extension.WeightSound

@[expose] public section

open C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.SineSDPMath C1aLower.A1.Cert1440
namespace Data011
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
def gain : Int := 1327004100798871998221892230554
theorem source : certifiedBudget buckets (unpackBuckets180 Leaf011_P2B.neg) Leaf011.eps gain = some budget := by decide +kernel
theorem endpoint_gap {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000) (hb : Leaf011.bb.holdsB D) :
    ∃ ep, runEndpoints Leaf011.eps = some ep ∧ evalAcc (varVal D) ep < 200*(gain:ℝ) :=
  budget_bridge hΩ source (within_budget hΩ hb)
#print axioms endpoint_gap
end Data011
