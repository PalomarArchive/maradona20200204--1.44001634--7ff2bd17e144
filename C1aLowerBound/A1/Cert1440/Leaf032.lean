/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf032_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf032

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 10000, -10000, -600, -350, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 487966229905878464), (1, 18559186401), (2, 8534254886), (3, 6363671259), (9, 67422336182), (10, 12624921357), (4, 278723932602), (5, 17771555147), (6, 7852260449), (7, 5824075006)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf032_P2B.neg)) [unpackBuckets160 Leaf032_P0.neg, unpackBuckets160 Leaf032_P1.neg, unpackBuckets160 Leaf032_P2.neg, unpackBuckets160 Leaf032_P3.neg, unpackBuckets160 Leaf032_P4.neg, unpackBuckets160 Leaf032_P5.neg, unpackBuckets160 Leaf032_P6.neg, unpackBuckets160 Leaf032_P7.neg, unpackBuckets160 Leaf032_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf032
