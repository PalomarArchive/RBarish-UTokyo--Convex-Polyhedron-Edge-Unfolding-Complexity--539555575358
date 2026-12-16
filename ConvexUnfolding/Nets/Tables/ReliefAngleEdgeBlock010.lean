module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge5400 : (List.range' 5400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5420 : (List.range' 5420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5440 : (List.range' 5440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5460 : (List.range' 5460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5480 : (List.range' 5480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5500 : (List.range' 5500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5520 : (List.range' 5520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5540 : (List.range' 5540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5560 : (List.range' 5560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5580 : (List.range' 5580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5600 : (List.range' 5600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5620 : (List.range' 5620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5640 : (List.range' 5640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5660 : (List.range' 5660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5680 : (List.range' 5680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5700 : (List.range' 5700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5720 : (List.range' 5720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5740 : (List.range' 5740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5760 : (List.range' 5760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5780 : (List.range' 5780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5800 : (List.range' 5800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5820 : (List.range' 5820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5840 : (List.range' 5840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5860 : (List.range' 5860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5880 : (List.range' 5880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5900 : (List.range' 5900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5920 : (List.range' 5920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge10 (a : Nat) (lo : 5400≤a) (hi : a<5940) : numericAngleCheck a=true := by
  by_cases s5660 : a<5660
  ·
    by_cases s5520 : a<5520
    ·
      by_cases s5460 : a<5460
      ·
        by_cases s5420 : a<5420
        ·
          exact List.all_eq_true.mp reliefangleedge5400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5440 : a<5440
          ·
            exact List.all_eq_true.mp reliefangleedge5420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5480 : a<5480
        ·
          exact List.all_eq_true.mp reliefangleedge5460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5500 : a<5500
          ·
            exact List.all_eq_true.mp reliefangleedge5480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5580 : a<5580
      ·
        by_cases s5540 : a<5540
        ·
          exact List.all_eq_true.mp reliefangleedge5520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5560 : a<5560
          ·
            exact List.all_eq_true.mp reliefangleedge5540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5620 : a<5620
        ·
          by_cases s5600 : a<5600
          ·
            exact List.all_eq_true.mp reliefangleedge5580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5640 : a<5640
          ·
            exact List.all_eq_true.mp reliefangleedge5620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5800 : a<5800
    ·
      by_cases s5720 : a<5720
      ·
        by_cases s5680 : a<5680
        ·
          exact List.all_eq_true.mp reliefangleedge5660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5700 : a<5700
          ·
            exact List.all_eq_true.mp reliefangleedge5680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5760 : a<5760
        ·
          by_cases s5740 : a<5740
          ·
            exact List.all_eq_true.mp reliefangleedge5720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5780 : a<5780
          ·
            exact List.all_eq_true.mp reliefangleedge5760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5860 : a<5860
      ·
        by_cases s5820 : a<5820
        ·
          exact List.all_eq_true.mp reliefangleedge5800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5840 : a<5840
          ·
            exact List.all_eq_true.mp reliefangleedge5820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5900 : a<5900
        ·
          by_cases s5880 : a<5880
          ·
            exact List.all_eq_true.mp reliefangleedge5860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5920 : a<5920
          ·
            exact List.all_eq_true.mp reliefangleedge5900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
