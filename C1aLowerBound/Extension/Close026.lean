module
public import C1aLowerBound.Extension.Upper026
public import C1aLowerBound.Extension.Wide026
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data026
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-99826568999061037254686965928400) (6200*11419705012653326608903888684400+3844*4770405877643368026713632041800+2400*11560342557487700000000000000000+1500*1058958208046000000000000000000+10000*268550069228000000000000000000) ((294215527930177909381498928464)+(11244279211525552218180)+(3372118589892411553840)+(1812804528251278330560)+(10065318970938170107360)+(36067748375394136740284048844)+(4697353532917530530188)+(13713312195271658439812002)+(27384284379662919871080)+(7148667078922022557785)+(3621273712131788285560)) (1270236953286481)
theorem table : C1aLower.A1.Perturb.upper26 = 184837609031250112535683934 ∧
    C1aLower.A1.Perturb.threshold26 = budget*50000000 - 1270236953286481*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*184837609031250112535683934 + (LSCALE:ℤ)*1270236953286481) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf026.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf026_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide026.paid hΩ
  have hg : (200:ℝ)*817*(10^8*184837609031250112535683934 + (LSCALE:ℝ)*1270236953286481) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data026
