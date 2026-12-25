module
public import C1aLowerBound.Extension.Upper028
public import C1aLowerBound.Extension.Wide028
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data028
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-294141712379550062894407327054600) (6200*1957790080935079219846408637200+3844*84176093560600012158858111300400+2400*20086375441631030000000000000000+1500*1250522423460000000000000000000+10000*292073923096000000000000000000) ((442866070728208886761334334704)+(8148762530502468160160)+(2352910348339193381856)+(1243873652505300290760)+(6682634637042444770160)+(7465569529481636089688207550)+(3388914054427585364461)+(4616653257039755182323270)+(20355639333548438390250)+(5014078545800107638855)+(2490694304244790082010)) (1205026596735956)
theorem table : C1aLower.A1.Perturb.upper28 = 210994430317014020052619144 ∧
    C1aLower.A1.Perturb.threshold28 = budget*50000000 - 1205026596735956*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*210994430317014020052619144 + (LSCALE:ℤ)*1205026596735956) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf028.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf028_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide028.paid hΩ
  have hg : (200:ℝ)*817*(10^8*210994430317014020052619144 + (LSCALE:ℝ)*1205026596735956) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data028
