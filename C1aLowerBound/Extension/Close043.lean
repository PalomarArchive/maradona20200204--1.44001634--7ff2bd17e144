module
public import C1aLowerBound.Extension.Upper043
public import C1aLowerBound.Extension.Wide043
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data043
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-618208479238179117202662255214800) (6200*5134201506938382998874697684400+3844*21358746121937205124793964436400+2400*301115757469601700000000000000000+1500*3541537160196000000000000000000+10000*341333036628000000000000000000) ((1918417230763849913870564945408)+(26111902021761355704450)+(7444867314691675515436)+(3902343047082760277040)+(92608517706758733856716)+(4907936894789717715289)+(7823441676411060970739584)+(65005092755876912955074)+(15915241715574762041355)+(7853943417565547250910)) (13650004956695589)
theorem table : C1aLower.A1.Perturb.upper43 = 1239690810475113237860600632 ∧
    C1aLower.A1.Perturb.threshold43 = budget*50000000 - 13650004956695589*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*1239690810475113237860600632 + (LSCALE:ℤ)*13650004956695589) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf043.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf043_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide043.paid hΩ
  have hg : (200:ℝ)*817*(10^8*1239690810475113237860600632 + (LSCALE:ℝ)*13650004956695589) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data043
