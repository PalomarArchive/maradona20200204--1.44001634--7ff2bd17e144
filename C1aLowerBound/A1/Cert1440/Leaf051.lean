/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf051_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf051

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, 450, 10000, -10000, 10000, -10000, -400, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 519828361430855424), (1, 27715112791), (2, 13200232526), (3, 9998644402), (9, 39154418823), (10, 14477087819), (4, 9928292023358), (5, 38006786481), (6, 14916057201), (7, 10697167857)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf051_P2B.neg)) [unpackBuckets160 Leaf051_P0.neg, unpackBuckets160 Leaf051_P1.neg, unpackBuckets160 Leaf051_P2.neg, unpackBuckets160 Leaf051_P3.neg, unpackBuckets160 Leaf051_P4.neg, unpackBuckets160 Leaf051_P5.neg, unpackBuckets160 Leaf051_P6.neg, unpackBuckets160 Leaf051_P7.neg, unpackBuckets160 Leaf051_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf051
