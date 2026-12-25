module
public import C1aLowerBound.Extension.P2Bound
public import C1aLowerBound.A1.Cert1440.Leaf041_P2B

@[expose] public section

open C1aLower.A1.M345 C1aLower.A1.M345.Perturbed C1aLower.A1.Cert1440.Leaf041_P2B
open C1aLower.A1.SineSDPMath
namespace Wide041
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem charge_eq : periodFee p2 = 12944221100479250 := by decide +kernel
theorem paid {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000) :
    evalBucketsAcc (varVal D) (unpackBuckets180 neg) ≤ 200*unitCost*(12944221100479250:ℝ) := by
  have h := checkP2_integer hΩ chk
  rw [charge_eq] at h
  exact_mod_cast h
#print axioms charge_eq
#print axioms paid
end Wide041
