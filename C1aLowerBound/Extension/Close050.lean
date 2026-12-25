module
public import C1aLowerBound.Extension.Upper050
public import C1aLowerBound.Extension.Wide050
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data050
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-121816499698804747003568208093200) (6200*4812605603102050002062202901600+3844*9470167094433611732013155106600+2400*25331118846472710000000000000000+1500*2935685004206000000000000000000+10000*714173234888000000000000000000) ((1671506611542690587000758586880)+(38144472165534785606290)+(11268038442336312295464)+(6004158719133617659740)+(41998251465468997610165222436)+(15410001694774114773961)+(33779015985442675501071846)+(94695845759843983200888)+(24800899250919860472285)+(12421778180246783786360)) (14184694033030965)
theorem table : C1aLower.A1.Perturb.upper50 = 973516588220390493793846480 ∧
    C1aLower.A1.Perturb.threshold50 = budget*50000000 - 14184694033030965*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*973516588220390493793846480 + (LSCALE:ℤ)*14184694033030965) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf050.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf050_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide050.paid hΩ
  have hg : (200:ℝ)*817*(10^8*973516588220390493793846480 + (LSCALE:ℝ)*14184694033030965) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data050
