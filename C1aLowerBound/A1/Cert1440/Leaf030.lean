/-
Copyright 2026 Pavel Akhtyamov.
Licensed under the Apache License, Version 2.0.
-/
module

public import C1aLowerBound.A1.Cert1440.Leaf030_P2B

@[expose] public section

namespace C1aLower.A1.Cert1440.Leaf030

open C1aLower.A1.M345

def bb : Box15 := ⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 350, -10000, 10000, -10000, -350, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩
def eps : List (Nat × Nat) := [(0, 546640717504910272), (1, 11132732670), (2, 5223177683), (3, 3928138772), (9, 19722039569), (10, 6222831608), (4, 483290600900), (5, 13034187283), (6, 5371716921), (7, 3908196335)]
def raw : List Nat := [
  0x0
]

theorem chk : checkPartCloseL1BP2Neg bb (unpackCert raw) eps (some (unpackBuckets180 Leaf030_P2B.neg)) [unpackBuckets160 Leaf030_P0.neg, unpackBuckets160 Leaf030_P1.neg, unpackBuckets160 Leaf030_P2.neg, unpackBuckets160 Leaf030_P3.neg, unpackBuckets160 Leaf030_P4.neg, unpackBuckets160 Leaf030_P5.neg, unpackBuckets160 Leaf030_P6.neg, unpackBuckets160 Leaf030_P7.neg, unpackBuckets160 Leaf030_P8.neg] = true := by decide +kernel

end C1aLower.A1.Cert1440.Leaf030
