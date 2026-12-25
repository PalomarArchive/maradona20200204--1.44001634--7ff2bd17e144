/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf050_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf050

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, -10000, 450, -10000, 10000, 550, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 444359759355717120), (1, 35993520643), (2, 17302244934), (3, 13158390499), (9, 17476869576399974), (10, 40389371897), (4, 6051209318766), (5, 40915640148), (6, 17930648673), (7, 13210808356)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf050_P2B.neg)) [unpackBuckets160 Leaf050_P0.neg, unpackBuckets160 Leaf050_P1.neg, unpackBuckets160 Leaf050_P2.neg, unpackBuckets160 Leaf050_P3.neg, unpackBuckets160 Leaf050_P4.neg, unpackBuckets160 Leaf050_P5.neg, unpackBuckets160 Leaf050_P6.neg, unpackBuckets160 Leaf050_P7.neg, unpackBuckets160 Leaf050_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf050
