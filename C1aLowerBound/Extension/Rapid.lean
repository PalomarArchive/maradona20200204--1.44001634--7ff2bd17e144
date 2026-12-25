module
public import C1aLowerBound.Extension.EnergyFast
public import C1aLowerBound.Extension.Ticket

@[expose] public section

namespace C1aLower.A1.M345.Loss
open C1aLower.A1.SineSDPMath
theorem rapid_checked {D : NormDensity} {bb : Box15} {raw : List Nat} {b : BucketsAcc}
    (hΩ : D.Ω ≤ 72000817/50000000) (hb : bb.holdsB D)
    (chk : checkPartEqB bb (unpackCert raw) b = true) {us : List (List Int)} {q : Poly}
    (he : clean (rapid bb (unpackCert raw) us) = q) : Bound D b q := by
  unfold Bound
  rw [← he,clean_eq,rapid_eq,quick_eq]
  exact packed_bound hΩ hb chk us
#print axioms rapid_checked
end C1aLower.A1.M345.Loss
