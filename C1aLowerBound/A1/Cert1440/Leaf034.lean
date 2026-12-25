/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf034_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf034

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, -10000, 200, -10000, -1150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 349972225535574336), (1, 9632621053), (2, 4564794331), (3, 3457028395), (9, 20263487109), (10, 6037146641), (4, 374218293699622656), (5, 10804298714), (6, 4515543746), (7, 3318468943)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf034_P2B.neg)) [unpackBuckets160 Leaf034_P0.neg, unpackBuckets160 Leaf034_P1.neg, unpackBuckets160 Leaf034_P2.neg, unpackBuckets160 Leaf034_P3.neg, unpackBuckets160 Leaf034_P4.neg, unpackBuckets160 Leaf034_P5.neg, unpackBuckets160 Leaf034_P6.neg, unpackBuckets160 Leaf034_P7.neg, unpackBuckets160 Leaf034_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf034
