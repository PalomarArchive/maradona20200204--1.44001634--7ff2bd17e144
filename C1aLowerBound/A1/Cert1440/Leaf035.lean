/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf035_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf035

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, -10000, 200, -1150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 273402807493636256), (1, 14763857156), (2, 6925971546), (3, 5207836105), (4, 349931467720420288), (5, 16007012029), (6, 6717834899), (7, 4930704004)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf035_P2B.neg)) [unpackBuckets160 Leaf035_P0.neg, unpackBuckets160 Leaf035_P1.neg, unpackBuckets160 Leaf035_P2.neg, unpackBuckets160 Leaf035_P3.neg, unpackBuckets160 Leaf035_P4.neg, unpackBuckets160 Leaf035_P5.neg, unpackBuckets160 Leaf035_P6.neg, unpackBuckets160 Leaf035_P7.neg, unpackBuckets160 Leaf035_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf035
