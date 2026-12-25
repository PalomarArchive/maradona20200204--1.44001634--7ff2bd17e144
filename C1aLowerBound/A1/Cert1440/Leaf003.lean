/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf003_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf003

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -10000, -200, -10000, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 417553129754648192), (1, 7495223531), (2, 3536811291), (3, 2676199125), (9, 181049206673), (10, 8767035687), (4, 42225746221075856), (5, 7816029769), (6, 3335016193), (7, 2474900502)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf003_P2B.neg)) [unpackBuckets160 Leaf003_P0.neg, unpackBuckets160 Leaf003_P1.neg, unpackBuckets160 Leaf003_P2.neg, unpackBuckets160 Leaf003_P3.neg, unpackBuckets160 Leaf003_P4.neg, unpackBuckets160 Leaf003_P5.neg, unpackBuckets160 Leaf003_P6.neg, unpackBuckets160 Leaf003_P7.neg, unpackBuckets160 Leaf003_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf003
