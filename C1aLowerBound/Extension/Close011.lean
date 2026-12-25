module
public import C1aLowerBound.Extension.Upper011
public import C1aLowerBound.Extension.Wide011
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data011
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-602350809516609189516619060316400) (6200*3215064218106065074331067332400+3844*5658304869655438046625212872000+2400*21875430349727970000000000000000+1500*2410742746284000000000000000000+10000*1634986586000000000000000000) ((1163075057249616748997008983872)+(17786060703258705868710)+(5055271957344631070344)+(2650513791833555968080)+(11815449571692184450720)+(163927587121984148205393467568)+(6881096558831878849488)+(1357563697770936186053263)+(39457781743427462537754)+(10137642407486289876705)+(5079756596208595104050)) (40428274218)
theorem table : C1aLower.A1.Perturb.upper11 = 1427943846003684766605687430 ∧
    C1aLower.A1.Perturb.threshold11 = budget*50000000 - 40428274218*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*1427943846003684766605687430 + (LSCALE:ℤ)*40428274218) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf011.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf011_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide011.paid hΩ
  have hg : (200:ℝ)*817*(10^8*1427943846003684766605687430 + (LSCALE:ℝ)*40428274218) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data011
