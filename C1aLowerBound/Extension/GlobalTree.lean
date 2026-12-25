/-
Copyright 2026 Pavel Akhtyamov. Apache-2.0.
Adapted from Cert1440/Main.lean at 484d092.
The split positions and boxes are unchanged. Each terminal branch now
uses the corresponding Exclude module at the increased cap.
-/
module
public import C1aLowerBound.A1.M345Bridge
public import C1aLowerBound.Extension.Exclude001
public import C1aLowerBound.Extension.Exclude002
public import C1aLowerBound.Extension.Exclude003
public import C1aLowerBound.Extension.Exclude004
public import C1aLowerBound.Extension.Exclude005
public import C1aLowerBound.Extension.Exclude006
public import C1aLowerBound.Extension.Exclude007
public import C1aLowerBound.Extension.Exclude008
public import C1aLowerBound.Extension.Exclude009
public import C1aLowerBound.Extension.Exclude010
public import C1aLowerBound.Extension.Exclude011
public import C1aLowerBound.Extension.Exclude012
public import C1aLowerBound.Extension.Exclude013
public import C1aLowerBound.Extension.Exclude014
public import C1aLowerBound.Extension.Exclude015
public import C1aLowerBound.Extension.Exclude016
public import C1aLowerBound.Extension.Exclude017
public import C1aLowerBound.Extension.Exclude018
public import C1aLowerBound.Extension.Exclude019
public import C1aLowerBound.Extension.Exclude020
public import C1aLowerBound.Extension.Exclude021
public import C1aLowerBound.Extension.Exclude022
public import C1aLowerBound.Extension.Exclude023
public import C1aLowerBound.Extension.Exclude024
public import C1aLowerBound.Extension.Exclude025
public import C1aLowerBound.Extension.Exclude026
public import C1aLowerBound.Extension.Exclude027
public import C1aLowerBound.Extension.Exclude028
public import C1aLowerBound.Extension.Exclude029
public import C1aLowerBound.Extension.Exclude030
public import C1aLowerBound.Extension.Exclude031
public import C1aLowerBound.Extension.Exclude032
public import C1aLowerBound.Extension.Exclude033
public import C1aLowerBound.Extension.Exclude034
public import C1aLowerBound.Extension.Exclude035
public import C1aLowerBound.Extension.Exclude036
public import C1aLowerBound.Extension.Exclude037
public import C1aLowerBound.Extension.Exclude038
public import C1aLowerBound.Extension.Exclude039
public import C1aLowerBound.Extension.Exclude040
public import C1aLowerBound.Extension.Exclude041
public import C1aLowerBound.Extension.Exclude042
public import C1aLowerBound.Extension.Exclude043
public import C1aLowerBound.Extension.Exclude044
public import C1aLowerBound.Extension.Exclude045
public import C1aLowerBound.Extension.Exclude046
public import C1aLowerBound.Extension.Exclude047
public import C1aLowerBound.Extension.Exclude048
public import C1aLowerBound.Extension.Exclude049
public import C1aLowerBound.Extension.Exclude050
public import C1aLowerBound.Extension.Exclude051
public import C1aLowerBound.Extension.Exclude052

@[expose] public section

namespace C1aLower.A1.Cert1440
open C1aLower.A1.SineSDPMath C1aLower.A1.M345

theorem refute_144001634 (D : NormDensity) (hΩ : D.Ω ≤ 72000817 / 50000000) : False :=
  let h0 : (⟨0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D := Box15.holdsB_rootB D.hb1_nonneg
  splitBoxB h0 2 (0) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (0 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 0)])
    (fun (hL : (⟨0, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
      _root_.Data001.exclude hΩ hL
    )
    (fun (hR : (⟨0, 10000, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
      splitBoxB hR 3 (0) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (0 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 0)])
        (fun (hL : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
          splitBoxB hL 4 (0) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (0 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 0)])
            (fun (hL : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
              splitBoxB hL 6 (0) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (0 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 0)])
                (fun (hL : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                  splitBoxB hL 9 (-150) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-150 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -150)])
                    (fun (hL : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, -150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      _root_.Data002.exclude hΩ hL
                    )
                    (fun (hR : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -10000, 10000, -10000, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hR 7 (-200) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-200 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -200)])
                        (fun (hL : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -10000, -200, -10000, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          _root_.Data003.exclude hΩ hL
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, -10000, 0, -200, 10000, -10000, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          _root_.Data004.exclude hΩ hR
                        )
                    )
                )
                (fun (hR : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, 10000, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                  splitBoxB hR 5 (-500) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-500 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -500)])
                    (fun (hL : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -10000, -500, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      _root_.Data005.exclude hΩ hL
                    )
                    (fun (hR : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -500, 10000, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hR 7 (1750) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (1750 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 1750)])
                        (fun (hL : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -500, 10000, 0, 10000, -10000, 1750, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          _root_.Data006.exclude hΩ hL
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, -10000, 0, -10000, 0, -500, 10000, 0, 10000, 1750, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          _root_.Data007.exclude hΩ hR
                        )
                    )
                )
            )
            (fun (hR : (⟨0, 10000, 0, 10000, -10000, 0, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
              _root_.Data008.exclude hΩ hR
            )
        )
        (fun (hR : (⟨0, 10000, 0, 10000, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
          splitBoxB hR 4 (0) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (0 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 0)])
            (fun (hL : (⟨0, 10000, 0, 10000, 0, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
              splitBoxB hL 3 (1050) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (1050 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (0 : Int) ≤ 1050)])
                (fun (hL : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                  splitBoxB hL 6 (-1050) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-1050 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -1050)])
                    (fun (hL : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hL 9 (-500) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-500 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -500)])
                        (fun (hL : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -10000, -500, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          _root_.Data009.exclude hΩ hL
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -500, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hR 11 (850) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (850 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 850)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -500, 10000, -10000, 10000, -10000, 850, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data010.exclude hΩ hL
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -500, 10000, -10000, 10000, 850, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data011.exclude hΩ hR
                            )
                        )
                    )
                    (fun (hR : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hR 9 (-600) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-600 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -600)])
                        (fun (hL : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, -600, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hL 15 (750) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (750 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 750)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, -600, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 750⟩ : Box15).holdsB D) =>
                              _root_.Data012.exclude hΩ hL
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, -600, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, 750, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data013.exclude hΩ hR
                            )
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -600, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hR 12 (1050) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (1050 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 1050)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -600, 10000, -10000, 10000, -10000, 10000, -10000, 1050, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data014.exclude hΩ hL
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 0, 1050, -10000, 0, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -600, 10000, -10000, 10000, -10000, 10000, 1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data015.exclude hΩ hR
                            )
                        )
                    )
                )
                (fun (hR : (⟨0, 10000, 0, 10000, 1050, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                  _root_.Data016.exclude hΩ hR
                )
            )
            (fun (hR : (⟨0, 10000, 0, 10000, 0, 10000, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
              splitBoxB hR 3 (2200) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (2200 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (0 : Int) ≤ 2200)])
                (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                  splitBoxB hL 7 (-1050) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-1050 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -1050)])
                    (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hL 9 (-450) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-450 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -450)])
                        (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -10000, -450, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          _root_.Data017.exclude hΩ hL
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hR 15 (100) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (100 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 100)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 100⟩ : Box15).holdsB D) =>
                              splitBoxB hL 13 (-50) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-50 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -50)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, -50, -10000, 10000, -10000, 100⟩ : Box15).holdsB D) =>
                                  _root_.Data018.exclude hΩ hL
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -50, 10000, -10000, 10000, -10000, 100⟩ : Box15).holdsB D) =>
                                  _root_.Data019.exclude hΩ hR
                                )
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, 100, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hR 11 (350) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (350 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 350)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, -10000, 350, -10000, 10000, -10000, 10000, -10000, 10000, 100, 10000⟩ : Box15).holdsB D) =>
                                  _root_.Data020.exclude hΩ hL
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -450, 10000, -10000, 10000, 350, 10000, -10000, 10000, -10000, 10000, -10000, 10000, 100, 10000⟩ : Box15).holdsB D) =>
                                  _root_.Data021.exclude hΩ hR
                                )
                            )
                        )
                    )
                    (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hR 9 (-1050) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-1050 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -1050)])
                        (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hL 11 (-550) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-550 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -550)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -10000, -550, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data022.exclude hΩ hL
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -10000, -1050, -10000, 10000, -550, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data023.exclude hΩ hR
                            )
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hR 8 (-400) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-400 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -400)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -10000, -400, -1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data024.exclude hΩ hL
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 0, 2200, 0, 10000, -10000, 10000, -10000, 10000, -1050, 10000, -400, 10000, -1050, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              _root_.Data025.exclude hΩ hR
                            )
                        )
                    )
                )
                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                  splitBoxB hR 6 (250) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (250 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 250)])
                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 10000, -10000, 250, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hL 5 (400) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (400 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 400)])
                        (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hL 7 (1000) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (1000 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 1000)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hL 9 (800) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (800 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 800)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 10000, -10000, 800, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hL 8 (950) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (950 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 950)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 950, -10000, 800, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data026.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, 950, 10000, -10000, 800, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data027.exclude hΩ hR
                                    )
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 10000, 800, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hR 11 (-1100) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-1100 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -1100)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 10000, 800, 10000, -10000, 10000, -10000, -1100, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data028.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, -10000, 1000, -10000, 10000, 800, 10000, -10000, 10000, -1100, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data029.exclude hΩ hR
                                    )
                                )
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hR 11 (-350) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-350 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -350)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, -350, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hL 9 (350) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (350 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 350)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 350, -10000, 10000, -10000, -350, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data030.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, 350, 10000, -10000, 10000, -10000, -350, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data031.exclude hΩ hR
                                    )
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -350, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hR 10 (-600) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-600 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -600)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 10000, -10000, -600, -350, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data032.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 400, -10000, 250, 1000, 10000, -10000, 10000, -10000, 10000, -600, 10000, -350, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data033.exclude hΩ hR
                                    )
                                )
                            )
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hR 8 (200) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (200 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 200)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, -10000, 200, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hL 9 (-1150) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-1150 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -1150)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, -10000, 200, -10000, -1150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  _root_.Data034.exclude hΩ hL
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, -10000, 200, -1150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  _root_.Data035.exclude hΩ hR
                                )
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, 200, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hR 11 (-1150) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-1150 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -1150)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, 200, 10000, -10000, 10000, -10000, 10000, -10000, -1150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hL 7 (900) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (900 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 900)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 900, 200, 10000, -10000, 10000, -10000, 10000, -10000, -1150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data036.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, 900, 10000, 200, 10000, -10000, 10000, -10000, 10000, -10000, -1150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data037.exclude hΩ hR
                                    )
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 400, 10000, -10000, 250, -10000, 10000, 200, 10000, -10000, 10000, -10000, 10000, -1150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  _root_.Data038.exclude hΩ hR
                                )
                            )
                        )
                    )
                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 10000, 250, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                      splitBoxB hR 5 (650) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (650 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 650)])
                        (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hL 9 (0) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (0 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 0)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hL 8 (700) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (700 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 700)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 700, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  _root_.Data039.exclude hΩ hL
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, 700, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hR 15 (-50) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-50 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -50)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, 700, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, -50⟩ : Box15).holdsB D) =>
                                      _root_.Data040.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, 700, 10000, -10000, 0, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -50, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data041.exclude hΩ hR
                                    )
                                )
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 10000, 0, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hR 11 (150) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (150 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 150)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 10000, 0, 10000, -10000, 10000, -10000, 150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  _root_.Data042.exclude hΩ hL
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 10000, 0, 10000, -10000, 10000, 150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hR 8 (1500) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (1500 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 1500)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, -10000, 1500, 0, 10000, -10000, 10000, 150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data043.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, -10000, 650, 250, 10000, -10000, 10000, 1500, 10000, 0, 10000, -10000, 10000, 150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data044.exclude hΩ hR
                                    )
                                )
                            )
                        )
                        (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                          splitBoxB hR 7 (600) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (600 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 600)])
                            (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hL 9 (-1300) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-1300 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -1300)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -10000, -1300, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hL 11 (-150) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-150 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -150)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -10000, -1300, -10000, 10000, -10000, -150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data045.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -10000, -1300, -10000, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data046.exclude hΩ hR
                                    )
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -1300, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hR 10 (-150) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-150 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -150)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -1300, 10000, -10000, -150, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data047.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, -10000, 600, -10000, 10000, -1300, 10000, -150, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data048.exclude hΩ hR
                                    )
                                )
                            )
                            (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                              splitBoxB hR 9 (450) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (450 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 450)])
                                (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, -10000, 450, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hL 11 (550) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (550 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ 550)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, -10000, 450, -10000, 10000, -10000, 550, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data049.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, -10000, 450, -10000, 10000, 550, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data050.exclude hΩ hR
                                    )
                                )
                                (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, 450, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                  splitBoxB hR 11 (-400) (by unfold Box15.tightHi; simp only [min_eq_right (by decide : (-400 : Int) ≤ 10000)]) (by unfold Box15.tightLo; simp only [max_eq_right (by decide : (-10000 : Int) ≤ -400)])
                                    (fun (hL : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, 450, 10000, -10000, 10000, -10000, -400, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data051.exclude hΩ hL
                                    )
                                    (fun (hR : (⟨0, 10000, 0, 10000, 2200, 10000, 0, 10000, 650, 10000, 250, 10000, 600, 10000, -10000, 10000, 450, 10000, -10000, 10000, -400, 10000, -10000, 10000, -10000, 10000, -10000, 10000, -10000, 10000⟩ : Box15).holdsB D) =>
                                      _root_.Data052.exclude hΩ hR
                                    )
                                )
                            )
                        )
                    )
                )
            )
        )
    )


end C1aLower.A1.Cert1440

