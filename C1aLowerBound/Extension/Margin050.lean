module
public import C1aLowerBound.Extension.Close050
public import C1aLowerBound.Extension.WeightSound

@[expose] public section

open C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.SineSDPMath C1aLower.A1.Cert1440
namespace Data050
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
def gain : Int := 1713538844769339240075882676150
theorem source : certifiedBudget buckets (unpackBuckets180 Leaf050_P2B.neg) Leaf050.eps gain = some budget := by decide +kernel
theorem endpoint_gap {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000) (hb : Leaf050.bb.holdsB D) :
    ∃ ep, runEndpoints Leaf050.eps = some ep ∧ evalAcc (varVal D) ep < 200*(gain:ℝ) :=
  budget_bridge hΩ source (within_budget hΩ hb)
#print axioms endpoint_gap
end Data050
