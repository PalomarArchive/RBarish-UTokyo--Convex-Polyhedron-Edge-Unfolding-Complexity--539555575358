module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes0
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes1
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes2
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes3
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes4
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes5
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes6
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopes7
public import ConvexUnfolding.Nets.Tables.ReliefBaseReflections
public import ConvexUnfolding.Nets.Tables.ReliefCoarseTransfer

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Bounds for the raw gradients and their seven orthogonal images
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase

private theorem use_range (q l n : Nat) (hc : coarseSlopeRange l n=true)
    (hl : l≤q) (hu : q<l+n) : coarseSlopeCheck q=true :=
  List.all_eq_true.mp hc q (List.mem_range'_1.mpr ⟨hl,hu⟩)

theorem coarse_slope_checked (q : Nat) (hq : q<1797) : coarseSlopeCheck q=true := by
  by_cases h0 : q<40
  · exact use_range _ 0 40 coarse_range_0 (by omega) h0
  by_cases h40 : q<80
  · exact use_range _ 40 40 coarse_range_40 (by omega) h40
  by_cases h80 : q<120
  · exact use_range _ 80 40 coarse_range_80 (by omega) h80
  by_cases h120 : q<160
  · exact use_range _ 120 40 coarse_range_120 (by omega) h120
  by_cases h160 : q<200
  · exact use_range _ 160 40 coarse_range_160 (by omega) h160
  by_cases h200 : q<240
  · exact use_range _ 200 40 coarse_range_200 (by omega) h200
  by_cases h240 : q<280
  · exact use_range _ 240 40 coarse_range_240 (by omega) h240
  by_cases h280 : q<320
  · exact use_range _ 280 40 coarse_range_280 (by omega) h280
  by_cases h320 : q<360
  · exact use_range _ 320 40 coarse_range_320 (by omega) h320
  by_cases h360 : q<400
  · exact use_range _ 360 40 coarse_range_360 (by omega) h360
  by_cases h400 : q<440
  · exact use_range _ 400 40 coarse_range_400 (by omega) h400
  by_cases h440 : q<480
  · exact use_range _ 440 40 coarse_range_440 (by omega) h440
  by_cases h480 : q<520
  · exact use_range _ 480 40 coarse_range_480 (by omega) h480
  by_cases h520 : q<560
  · exact use_range _ 520 40 coarse_range_520 (by omega) h520
  by_cases h560 : q<600
  · exact use_range _ 560 40 coarse_range_560 (by omega) h560
  by_cases h600 : q<640
  · exact use_range _ 600 40 coarse_range_600 (by omega) h600
  by_cases h640 : q<680
  · exact use_range _ 640 40 coarse_range_640 (by omega) h640
  by_cases h680 : q<720
  · exact use_range _ 680 40 coarse_range_680 (by omega) h680
  by_cases h720 : q<760
  · exact use_range _ 720 40 coarse_range_720 (by omega) h720
  by_cases h760 : q<800
  · exact use_range _ 760 40 coarse_range_760 (by omega) h760
  by_cases h800 : q<840
  · exact use_range _ 800 40 coarse_range_800 (by omega) h800
  by_cases h840 : q<880
  · exact use_range _ 840 40 coarse_range_840 (by omega) h840
  by_cases h880 : q<920
  · exact use_range _ 880 40 coarse_range_880 (by omega) h880
  by_cases h920 : q<960
  · exact use_range _ 920 40 coarse_range_920 (by omega) h920
  by_cases h960 : q<1000
  · exact use_range _ 960 40 coarse_range_960 (by omega) h960
  by_cases h1000 : q<1040
  · exact use_range _ 1000 40 coarse_range_1000 (by omega) h1000
  by_cases h1040 : q<1080
  · exact use_range _ 1040 40 coarse_range_1040 (by omega) h1040
  by_cases h1080 : q<1120
  · exact use_range _ 1080 40 coarse_range_1080 (by omega) h1080
  by_cases h1120 : q<1160
  · exact use_range _ 1120 40 coarse_range_1120 (by omega) h1120
  by_cases h1160 : q<1200
  · exact use_range _ 1160 40 coarse_range_1160 (by omega) h1160
  by_cases h1200 : q<1240
  · exact use_range _ 1200 40 coarse_range_1200 (by omega) h1200
  by_cases h1240 : q<1280
  · exact use_range _ 1240 40 coarse_range_1240 (by omega) h1240
  by_cases h1280 : q<1320
  · exact use_range _ 1280 40 coarse_range_1280 (by omega) h1280
  by_cases h1320 : q<1360
  · exact use_range _ 1320 40 coarse_range_1320 (by omega) h1320
  by_cases h1360 : q<1400
  · exact use_range _ 1360 40 coarse_range_1360 (by omega) h1360
  by_cases h1400 : q<1440
  · exact use_range _ 1400 40 coarse_range_1400 (by omega) h1400
  by_cases h1440 : q<1480
  · exact use_range _ 1440 40 coarse_range_1440 (by omega) h1440
  by_cases h1480 : q<1520
  · exact use_range _ 1480 40 coarse_range_1480 (by omega) h1480
  by_cases h1520 : q<1560
  · exact use_range _ 1520 40 coarse_range_1520 (by omega) h1520
  by_cases h1560 : q<1600
  · exact use_range _ 1560 40 coarse_range_1560 (by omega) h1560
  by_cases h1600 : q<1640
  · exact use_range _ 1600 40 coarse_range_1600 (by omega) h1600
  by_cases h1640 : q<1680
  · exact use_range _ 1640 40 coarse_range_1640 (by omega) h1640
  by_cases h1680 : q<1720
  · exact use_range _ 1680 40 coarse_range_1680 (by omega) h1680
  by_cases h1720 : q<1760
  · exact use_range _ 1720 40 coarse_range_1720 (by omega) h1720
  exact use_range _ 1760 37 coarse_range_1760 (by omega) hq

theorem raw_coarse_slopes (q : Nat) (hq : q<1797) :
    Box (gradient rawPoint coarseRaw (F0 q)) 2 ∧
    Box (gradient rawPoint tinyRaw (F0 q)) (8/(2:Rat)^768) := by
  have hh := coarse_slope_checked q hq
  simp only [coarseSlopeCheck,gradBoxB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact ⟨⟨⟨hh.1.1,hh.1.2.1⟩,hh.1.2.2⟩,⟨⟨hh.2.1,hh.2.2.1⟩,hh.2.2.2⟩⟩

#print axioms raw_coarse_slopes
end ConvexUnfolding.SectionK.ReliefPackets
