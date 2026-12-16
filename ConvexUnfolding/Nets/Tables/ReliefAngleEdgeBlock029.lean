module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge15660 : (List.range' 15660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15680 : (List.range' 15680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15700 : (List.range' 15700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15720 : (List.range' 15720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15740 : (List.range' 15740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15760 : (List.range' 15760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15780 : (List.range' 15780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15800 : (List.range' 15800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15820 : (List.range' 15820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15840 : (List.range' 15840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15860 : (List.range' 15860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15880 : (List.range' 15880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15900 : (List.range' 15900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15920 : (List.range' 15920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15940 : (List.range' 15940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15960 : (List.range' 15960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge15980 : (List.range' 15980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16000 : (List.range' 16000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16020 : (List.range' 16020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16040 : (List.range' 16040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16060 : (List.range' 16060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16080 : (List.range' 16080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16100 : (List.range' 16100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16120 : (List.range' 16120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16140 : (List.range' 16140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16160 : (List.range' 16160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge16180 : (List.range' 16180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge29 (a : Nat) (lo : 15660≤a) (hi : a<16200) : numericAngleCheck a=true := by
  by_cases s15920 : a<15920
  ·
    by_cases s15780 : a<15780
    ·
      by_cases s15720 : a<15720
      ·
        by_cases s15680 : a<15680
        ·
          exact List.all_eq_true.mp reliefangleedge15660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15700 : a<15700
          ·
            exact List.all_eq_true.mp reliefangleedge15680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15740 : a<15740
        ·
          exact List.all_eq_true.mp reliefangleedge15720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15760 : a<15760
          ·
            exact List.all_eq_true.mp reliefangleedge15740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s15840 : a<15840
      ·
        by_cases s15800 : a<15800
        ·
          exact List.all_eq_true.mp reliefangleedge15780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15820 : a<15820
          ·
            exact List.all_eq_true.mp reliefangleedge15800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s15880 : a<15880
        ·
          by_cases s15860 : a<15860
          ·
            exact List.all_eq_true.mp reliefangleedge15840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15900 : a<15900
          ·
            exact List.all_eq_true.mp reliefangleedge15880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s16060 : a<16060
    ·
      by_cases s15980 : a<15980
      ·
        by_cases s15940 : a<15940
        ·
          exact List.all_eq_true.mp reliefangleedge15920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s15960 : a<15960
          ·
            exact List.all_eq_true.mp reliefangleedge15940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge15960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16020 : a<16020
        ·
          by_cases s16000 : a<16000
          ·
            exact List.all_eq_true.mp reliefangleedge15980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16040 : a<16040
          ·
            exact List.all_eq_true.mp reliefangleedge16020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16120 : a<16120
      ·
        by_cases s16080 : a<16080
        ·
          exact List.all_eq_true.mp reliefangleedge16060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16100 : a<16100
          ·
            exact List.all_eq_true.mp reliefangleedge16080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16160 : a<16160
        ·
          by_cases s16140 : a<16140
          ·
            exact List.all_eq_true.mp reliefangleedge16120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s16180 : a<16180
          ·
            exact List.all_eq_true.mp reliefangleedge16160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge16180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
