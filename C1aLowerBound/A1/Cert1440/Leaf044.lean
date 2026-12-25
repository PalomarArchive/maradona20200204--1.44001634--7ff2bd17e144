/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf044_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf044

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, 1500, 10000, 0, 10000, -10000, 10000, 150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 542072752242872064), (1, 25983589047), (2, 11981840984), (3, 8930256081), (9, 38022918534), (10, 12965069365), (4, 424143589538), (5, 29956256153), (6, 12222430156), (7, 8831496011)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf044_P2B.neg)) [unpackBuckets160 Leaf044_P0.neg, unpackBuckets160 Leaf044_P1.neg, unpackBuckets160 Leaf044_P2.neg, unpackBuckets160 Leaf044_P3.neg, unpackBuckets160 Leaf044_P4.neg, unpackBuckets160 Leaf044_P5.neg, unpackBuckets160 Leaf044_P6.neg, unpackBuckets160 Leaf044_P7.neg, unpackBuckets160 Leaf044_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf044
