module
public import C1aLowerBound.Extension.Close043
public import C1aLowerBound.Extension.WeightSound

@[expose] public section

open C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.SineSDPMath C1aLower.A1.Cert1440
namespace Data043
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
def gain : Int := 1918425277955371199033001001262
theorem source : certifiedBudget buckets (unpackBuckets180 Leaf043_P2B.neg) Leaf043.eps gain = some budget := by decide +kernel
theorem endpoint_gap {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000) (hb : Leaf043.bb.holdsB D) :
    ∃ ep, runEndpoints Leaf043.eps = some ep ∧ evalAcc (varVal D) ep < 200*(gain:ℝ) :=
  budget_bridge hΩ source (within_budget hΩ hb)
#print axioms endpoint_gap
end Data043
