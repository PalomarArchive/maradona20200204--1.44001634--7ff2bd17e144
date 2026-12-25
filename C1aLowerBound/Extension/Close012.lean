module
public import C1aLowerBound.Extension.Upper012
public import C1aLowerBound.Extension.Wide012
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data012
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-570200078378450484921399398809400) (6200*2113357866967062443626330025200+3844*5945152462954552563742512016800+2400*15744323948371880000000000000000+1500*1842930764966000000000000000000+10000*569985944800000000000000000000) ((356181665673068566842170438960)+(8334143773624903611230)+(2359273193619619729672)+(1235007006174828378120)+(52210418821596425753532)+(1978966928217347565123)+(1060446678016240608233356)+(17291387485443880963634)+(4545155559513494419095)+(2296045122846617376520)) (8677111129923294)
theorem table : C1aLower.A1.Perturb.upper12 = 300953149067409666986895954 ∧
    C1aLower.A1.Perturb.threshold12 = budget*50000000 - 8677111129923294*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*300953149067409666986895954 + (LSCALE:ℤ)*8677111129923294) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf012.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf012_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide012.paid hΩ
  have hg : (200:ℝ)*817*(10^8*300953149067409666986895954 + (LSCALE:ℝ)*8677111129923294) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data012
