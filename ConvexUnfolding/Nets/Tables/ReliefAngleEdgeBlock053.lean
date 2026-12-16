module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge28620 : (List.range' 28620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28640 : (List.range' 28640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28660 : (List.range' 28660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28680 : (List.range' 28680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28700 : (List.range' 28700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28720 : (List.range' 28720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28740 : (List.range' 28740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28760 : (List.range' 28760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28780 : (List.range' 28780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28800 : (List.range' 28800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28820 : (List.range' 28820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28840 : (List.range' 28840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28860 : (List.range' 28860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28880 : (List.range' 28880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28900 : (List.range' 28900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28920 : (List.range' 28920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28940 : (List.range' 28940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28960 : (List.range' 28960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28980 : (List.range' 28980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29000 : (List.range' 29000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29020 : (List.range' 29020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29040 : (List.range' 29040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29060 : (List.range' 29060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29080 : (List.range' 29080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29100 : (List.range' 29100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29120 : (List.range' 29120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge29140 : (List.range' 29140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge53 (a : Nat) (lo : 28620≤a) (hi : a<29160) : numericAngleCheck a=true := by
  by_cases s28880 : a<28880
  ·
    by_cases s28740 : a<28740
    ·
      by_cases s28680 : a<28680
      ·
        by_cases s28640 : a<28640
        ·
          exact List.all_eq_true.mp reliefangleedge28620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28660 : a<28660
          ·
            exact List.all_eq_true.mp reliefangleedge28640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28700 : a<28700
        ·
          exact List.all_eq_true.mp reliefangleedge28680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28720 : a<28720
          ·
            exact List.all_eq_true.mp reliefangleedge28700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28800 : a<28800
      ·
        by_cases s28760 : a<28760
        ·
          exact List.all_eq_true.mp reliefangleedge28740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28780 : a<28780
          ·
            exact List.all_eq_true.mp reliefangleedge28760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28840 : a<28840
        ·
          by_cases s28820 : a<28820
          ·
            exact List.all_eq_true.mp reliefangleedge28800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28860 : a<28860
          ·
            exact List.all_eq_true.mp reliefangleedge28840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s29020 : a<29020
    ·
      by_cases s28940 : a<28940
      ·
        by_cases s28900 : a<28900
        ·
          exact List.all_eq_true.mp reliefangleedge28880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28920 : a<28920
          ·
            exact List.all_eq_true.mp reliefangleedge28900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28980 : a<28980
        ·
          by_cases s28960 : a<28960
          ·
            exact List.all_eq_true.mp reliefangleedge28940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29000 : a<29000
          ·
            exact List.all_eq_true.mp reliefangleedge28980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29080 : a<29080
      ·
        by_cases s29040 : a<29040
        ·
          exact List.all_eq_true.mp reliefangleedge29020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29060 : a<29060
          ·
            exact List.all_eq_true.mp reliefangleedge29040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29120 : a<29120
        ·
          by_cases s29100 : a<29100
          ·
            exact List.all_eq_true.mp reliefangleedge29080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29140 : a<29140
          ·
            exact List.all_eq_true.mp reliefangleedge29120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge29140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
