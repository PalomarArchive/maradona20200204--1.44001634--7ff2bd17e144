module
public import C1aLowerBound.Extension.Upper002
public import C1aLowerBound.Extension.Wide002
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data002
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-141348415907982199660833257539400) (6200*4363266549491286754912923709600+3844*5324186100571261510184322760400+2400*11495293747963550000000000000000+1500*1399602899778000000000000000000+10000*196749865414000000000000000000) ((313067899447694713562949852560)+(6612526714539682880370)+(1941706164915454761444)+(1034994450569767987800)+(5271574467808941249040)+(28861208717828217226451043732)+(2801139469440684682893)+(68343054645009478761618809320)+(15222414080857568242368)+(3927738787793907160200)+(1991291024372656091020)) (573880605030728)
theorem table : C1aLower.A1.Perturb.upper2 = 222012801435303046325099374 ∧
    C1aLower.A1.Perturb.threshold2 = budget*50000000 - 573880605030728*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*222012801435303046325099374 + (LSCALE:ℤ)*573880605030728) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf002.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf002_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide002.paid hΩ
  have hg : (200:ℝ)*817*(10^8*222012801435303046325099374 + (LSCALE:ℝ)*573880605030728) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data002
