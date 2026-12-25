module
public import C1aLowerBound.Extension.Upper004
public import C1aLowerBound.Extension.Wide004
public import C1aLowerBound.Extension.Replay

@[expose] public section

open C1aLower.A1 C1aLower.A1.M345 C1aLower.A1.M345.Loss C1aLower.A1.M345.Perturbed C1aLower.A1.SineSDPMath
namespace Data004
def allowance (p0 weighted gain _z : ℤ) := -p0 - (weighted+9999)/10000 + 200*gain
def budget : ℤ := allowance (-1479844334139096594013156050108200) (6200*10835717732001844575354852819200+3844*36484525312806273368071751555600+2400*442819156704338910000000000000000+1500*2715690582236000000000000000000+10000*16336040764000000000000000000) ((1527229526051842001941344321728)+(20504207056496471715750)+(5942844426994445456472)+(3146607462592214054220)+(92460900565998014412474)+(4543276230325955559283)+(159273885648158224064507940160)+(44949450204255123010200)+(11595280177524087233700)+(5878469632638539523080)) (441324614016)
theorem table : C1aLower.A1.Perturb.upper4 = 866818538854311844169561284 ∧
    C1aLower.A1.Perturb.threshold4 = budget*50000000 - 441324614016*817*200*10^16 := by decide +kernel
theorem gap : 200*817*(10^8*866818538854311844169561284 + (LSCALE:ℤ)*441324614016) < 50000000*budget := by decide +kernel
theorem within_budget {D : NormDensity} (hΩ : D.Ω ≤ 72000817/50000000)
    (hb : Cert1440.Leaf004.bb.holdsB D) :
    10^8 * (buckets.map (evalBucketsAcc (varVal D))).sum +
      evalBucketsAcc (varVal D) (unpackBuckets180 Cert1440.Leaf004_P2B.neg) < (budget:ℝ) := by
  have ho := upper hΩ hb
  have hw := Wide004.paid hΩ
  have hg : (200:ℝ)*817*(10^8*866818538854311844169561284 + (LSCALE:ℝ)*441324614016) < 50000000*(budget:ℝ) := by
    exact_mod_cast gap
  unfold increment at ho
  unfold unitCost at hw
  linarith only [ho,hw,hg]
#check @within_budget
#print axioms table
#print axioms within_budget
end Data004
