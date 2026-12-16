module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge8640 : (List.range' 8640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8660 : (List.range' 8660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8680 : (List.range' 8680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8700 : (List.range' 8700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8720 : (List.range' 8720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8740 : (List.range' 8740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8760 : (List.range' 8760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8780 : (List.range' 8780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8800 : (List.range' 8800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8820 : (List.range' 8820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8840 : (List.range' 8840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8860 : (List.range' 8860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8880 : (List.range' 8880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8900 : (List.range' 8900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8920 : (List.range' 8920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8940 : (List.range' 8940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8960 : (List.range' 8960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge8980 : (List.range' 8980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9000 : (List.range' 9000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9020 : (List.range' 9020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9040 : (List.range' 9040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9060 : (List.range' 9060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9080 : (List.range' 9080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9100 : (List.range' 9100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9120 : (List.range' 9120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9140 : (List.range' 9140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge9160 : (List.range' 9160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge16 (a : Nat) (lo : 8640≤a) (hi : a<9180) : numericAngleCheck a=true := by
  by_cases s8900 : a<8900
  ·
    by_cases s8760 : a<8760
    ·
      by_cases s8700 : a<8700
      ·
        by_cases s8660 : a<8660
        ·
          exact List.all_eq_true.mp reliefangleedge8640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8680 : a<8680
          ·
            exact List.all_eq_true.mp reliefangleedge8660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8720 : a<8720
        ·
          exact List.all_eq_true.mp reliefangleedge8700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8740 : a<8740
          ·
            exact List.all_eq_true.mp reliefangleedge8720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8820 : a<8820
      ·
        by_cases s8780 : a<8780
        ·
          exact List.all_eq_true.mp reliefangleedge8760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8800 : a<8800
          ·
            exact List.all_eq_true.mp reliefangleedge8780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8860 : a<8860
        ·
          by_cases s8840 : a<8840
          ·
            exact List.all_eq_true.mp reliefangleedge8820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8880 : a<8880
          ·
            exact List.all_eq_true.mp reliefangleedge8860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s9040 : a<9040
    ·
      by_cases s8960 : a<8960
      ·
        by_cases s8920 : a<8920
        ·
          exact List.all_eq_true.mp reliefangleedge8900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s8940 : a<8940
          ·
            exact List.all_eq_true.mp reliefangleedge8920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9000 : a<9000
        ·
          by_cases s8980 : a<8980
          ·
            exact List.all_eq_true.mp reliefangleedge8960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge8980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9020 : a<9020
          ·
            exact List.all_eq_true.mp reliefangleedge9000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9100 : a<9100
      ·
        by_cases s9060 : a<9060
        ·
          exact List.all_eq_true.mp reliefangleedge9040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9080 : a<9080
          ·
            exact List.all_eq_true.mp reliefangleedge9060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9140 : a<9140
        ·
          by_cases s9120 : a<9120
          ·
            exact List.all_eq_true.mp reliefangleedge9100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9160 : a<9160
          ·
            exact List.all_eq_true.mp reliefangleedge9140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge9160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
