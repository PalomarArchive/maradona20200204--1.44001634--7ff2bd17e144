/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf037_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf037

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, 900, 10000, 200, 10000, -10000, 10000, -10000, 10000, -10000, -1150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 456982586912399040), (1, 20255337574), (2, 9457637134), (3, 7100640647), (9, 29284153434), (10, 10517290802), (4, 112827278269159888), (5, 24176540065), (6, 9679724907), (7, 7008369510)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf037_P2B.neg)) [unpackBuckets160 Leaf037_P0.neg, unpackBuckets160 Leaf037_P1.neg, unpackBuckets160 Leaf037_P2.neg, unpackBuckets160 Leaf037_P3.neg, unpackBuckets160 Leaf037_P4.neg, unpackBuckets160 Leaf037_P5.neg, unpackBuckets160 Leaf037_P6.neg, unpackBuckets160 Leaf037_P7.neg, unpackBuckets160 Leaf037_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf037
