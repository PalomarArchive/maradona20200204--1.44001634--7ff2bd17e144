module
public import C1aLowerBound.Extension.Upper033
public import C1aLowerBound.Extension.Wide033
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data033
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-730995599576850798212384200310800) (6200*5794036327596047580093575070800+3844*8702375461126280046807535521600+2400*68676766924044590000000000000000+1500*2758999197488000000000000000000+10000*584060783422000000000000000000) ((1826324790747739149804763279296)+(50891597885322038227320)+(14790969728544907337320)+(7834672616296072083780)+(295257573256987352723724)+(11426515976770425584064)+(288386866582990505726764431168)+(123768104427708340033702)+(30950996683664870668065)+(15479501201960340478050)) (12939310976913221)
theorem table : C1aLower.A1.Perturb.upper33 = 882232253509855930087926318 ∧
    C1aLower.A1.Perturb.threshold33 = budget*50000000 - 12939310976913221*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*882232253509855930087926318 + (LSCALE:ℤ)*12939310976913221) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf033.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf033_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide033.paid hΩ
  have hg : (200:ℝ)*817*(10^8*882232253509855930087926318 + (LSCALE:ℝ)*12939310976913221) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data033
