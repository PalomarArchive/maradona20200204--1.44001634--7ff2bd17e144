/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf047_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf047

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -1300, 10000, -10000, -150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 376433220223136576), (1, 5928706229), (2, 2772845244), (3, 2086548166), (9, 10749367612), (10, 3461678567), (4, 366459719262845568), (5, 6773591549), (6, 2760781148), (7, 2011852203)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf047_P2B.neg)) [unpackBuckets160 Leaf047_P0.neg, unpackBuckets160 Leaf047_P1.neg, unpackBuckets160 Leaf047_P2.neg, unpackBuckets160 Leaf047_P3.neg, unpackBuckets160 Leaf047_P4.neg, unpackBuckets160 Leaf047_P5.neg, unpackBuckets160 Leaf047_P6.neg, unpackBuckets160 Leaf047_P7.neg, unpackBuckets160 Leaf047_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf047
