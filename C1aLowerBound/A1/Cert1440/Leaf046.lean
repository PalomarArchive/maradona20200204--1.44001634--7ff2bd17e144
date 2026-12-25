/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf046_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf046

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -10000, -1300, -10000, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 505499848778209216), (1, 37068313935), (2, 17364716114), (3, 13050914114), (9, 53222095610), (10, 18943287478), (4, 38471207274116720), (5, 45233396509), (6, 18060517308), (7, 13056444008)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf046_P2B.neg)) [unpackBuckets160 Leaf046_P0.neg, unpackBuckets160 Leaf046_P1.neg, unpackBuckets160 Leaf046_P2.neg, unpackBuckets160 Leaf046_P3.neg, unpackBuckets160 Leaf046_P4.neg, unpackBuckets160 Leaf046_P5.neg, unpackBuckets160 Leaf046_P6.neg, unpackBuckets160 Leaf046_P7.neg, unpackBuckets160 Leaf046_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf046
