/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf049_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf049

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, -10000, 450, -10000, 10000, -10000, 550, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 520857650119149952), (1, 44380669318), (2, 20831449443), (3, 15674707366), (9, 64040080783), (10, 22810448823), (4, 10822302534955), (5, 55045273791), (6, 21956351659), (7, 15864871084)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf049_P2B.neg)) [unpackBuckets160 Leaf049_P0.neg, unpackBuckets160 Leaf049_P1.neg, unpackBuckets160 Leaf049_P2.neg, unpackBuckets160 Leaf049_P3.neg, unpackBuckets160 Leaf049_P4.neg, unpackBuckets160 Leaf049_P5.neg, unpackBuckets160 Leaf049_P6.neg, unpackBuckets160 Leaf049_P7.neg, unpackBuckets160 Leaf049_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf049
