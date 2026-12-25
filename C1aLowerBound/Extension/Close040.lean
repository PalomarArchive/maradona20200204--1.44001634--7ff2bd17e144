module
public import C1aLowerBound.Extension.Upper040
public import C1aLowerBound.Extension.Wide040
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data040
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-846052663994916337604527591686400) (6200*2892221061298699349760274288400+3844*10314728847019865300709769938000+2400*34082863940546030000000000000000+1500*2522279573750000000000000000000+10000*741008889160000000000000000000) ((1780467570446645716922743267712)+(47464536442863777931750)+(13493636120072353985112)+(7068129253120759417260)+(202614586849576370836386)+(9684148853189319947273)+(13951604978116995001606329)+(109256657688395523495582)+(27756924480718656191745)+(13843061631763283013380)) (12066014095972065)
theorem table : C1aLower.A1.Perturb.upper40 = 874978669843527714688635640 ∧
    C1aLower.A1.Perturb.threshold40 = budget*50000000 - 12066014095972065*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*874978669843527714688635640 + (LSCALE:ℤ)*12066014095972065) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf040.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf040_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide040.paid hΩ
  have hg : (200:ℝ)*817*(10^8*874978669843527714688635640 + (LSCALE:ℝ)*12066014095972065) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data040
