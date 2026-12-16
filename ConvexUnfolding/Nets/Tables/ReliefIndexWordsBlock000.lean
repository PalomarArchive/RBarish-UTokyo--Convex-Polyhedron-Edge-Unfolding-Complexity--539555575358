module
public import ConvexUnfolding.Nets.Tables.ReliefIndexedTables
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefindexwords0 : (List.range' 0 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords12 : (List.range' 12 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords24 : (List.range' 24 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords36 : (List.range' 36 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords48 : (List.range' 48 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords60 : (List.range' 60 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords72 : (List.range' 72 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords84 : (List.range' 84 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords96 : (List.range' 96 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords108 : (List.range' 108 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords120 : (List.range' 120 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords132 : (List.range' 132 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords144 : (List.range' 144 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords156 : (List.range' 156 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords168 : (List.range' 168 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords180 : (List.range' 180 12).all indexWordsCheck=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefindexwords192 : (List.range' 192 8).all indexWordsCheck=true := by decide +kernel
theorem checkRegionReliefIndexWords0 (a : Nat) (lo : 0≤a) (hi : a<200) : indexWordsCheck a=true := by
  by_cases s96 : a<96
  ·
    by_cases s48 : a<48
    ·
      by_cases s24 : a<24
      ·
        by_cases s12 : a<12
        ·
          exact List.all_eq_true.mp reliefindexwords0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords12 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36 : a<36
        ·
          exact List.all_eq_true.mp reliefindexwords24 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords36 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s72 : a<72
      ·
        by_cases s60 : a<60
        ·
          exact List.all_eq_true.mp reliefindexwords48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords60 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s84 : a<84
        ·
          exact List.all_eq_true.mp reliefindexwords72 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords84 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s144 : a<144
    ·
      by_cases s120 : a<120
      ·
        by_cases s108 : a<108
        ·
          exact List.all_eq_true.mp reliefindexwords96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords108 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s132 : a<132
        ·
          exact List.all_eq_true.mp reliefindexwords120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords132 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s168 : a<168
      ·
        by_cases s156 : a<156
        ·
          exact List.all_eq_true.mp reliefindexwords144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefindexwords156 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s180 : a<180
        ·
          exact List.all_eq_true.mp reliefindexwords168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s192 : a<192
          ·
            exact List.all_eq_true.mp reliefindexwords180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefindexwords192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
