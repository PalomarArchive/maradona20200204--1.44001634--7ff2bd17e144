/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf011_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf011

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -500, 10000, -10000, 10000, 850, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 309196355541233728), (1, 16783111857), (2, 7762447214), (3, 5808723108), (8, 29583162866), (9, 68215722325021512), (10, 18035245776), (4, 243195423523), (5, 17048692959), (6, 7329351349), (7, 5402422255)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf011_P2B.neg)) [unpackBuckets160 Leaf011_P0.neg, unpackBuckets160 Leaf011_P1.neg, unpackBuckets160 Leaf011_P2.neg, unpackBuckets160 Leaf011_P3.neg, unpackBuckets160 Leaf011_P4.neg, unpackBuckets160 Leaf011_P5.neg, unpackBuckets160 Leaf011_P6.neg, unpackBuckets160 Leaf011_P7.neg, unpackBuckets160 Leaf011_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf011
