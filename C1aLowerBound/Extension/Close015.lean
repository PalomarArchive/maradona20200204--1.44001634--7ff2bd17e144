module
public import C1aLowerBound.Extension.Upper015
public import C1aLowerBound.Extension.Wide015
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data015
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-858310478022533300776262370557600) (6200*9153718367839854962516250684000+3844*4136089767121759832647837463000+2400*15405416964596120000000000000000+1500*2038121693786000000000000000000+10000*17805355966000000000000000000) ((359333840776345976085617584416)+(11903544574552509984770)+(3518716003439840675580)+(1880343464536461320220)+(13624519265768277999135403002)+(4702869218081158680600)+(11332611195235777117747134)+(29955878576444278829472)+(7654483823505650149095)+(3845572868897488375140)) (2796577091892)
theorem table : C1aLower.A1.Perturb.upper15 = 257106199927799201846518954 ∧
    C1aLower.A1.Perturb.threshold15 = budget*50000000 - 2796577091892*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*257106199927799201846518954 + (LSCALE:ℤ)*2796577091892) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf015.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf015_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide015.paid hΩ
  have hg : (200:ℝ)*817*(10^8*257106199927799201846518954 + (LSCALE:ℝ)*2796577091892) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data015
