/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf022_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf022

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -10000, -550, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 24567176797222704), (1, 1647163686), (2, 778359374), (3, 589103324), (9, 12921181440), (10, 1693919239), (4, 20947704390299332), (5, 1899690869), (6, 782315580), (7, 572490393)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf022_P2B.neg)) [unpackBuckets160 Leaf022_P0.neg, unpackBuckets160 Leaf022_P1.neg, unpackBuckets160 Leaf022_P2.neg, unpackBuckets160 Leaf022_P3.neg, unpackBuckets160 Leaf022_P4.neg, unpackBuckets160 Leaf022_P5.neg, unpackBuckets160 Leaf022_P6.neg, unpackBuckets160 Leaf022_P7.neg, unpackBuckets160 Leaf022_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf022
