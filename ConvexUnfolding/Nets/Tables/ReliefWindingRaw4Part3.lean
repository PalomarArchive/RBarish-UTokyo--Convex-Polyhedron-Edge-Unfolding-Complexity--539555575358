module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 1035 through 1079
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart1035 : (List.range' 1035 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1038 : (List.range' 1038 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1041 : (List.range' 1041 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1044 : (List.range' 1044 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1047 : (List.range' 1047 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1050 : (List.range' 1050 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1053 : (List.range' 1053 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1056 : (List.range' 1056 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1059 : (List.range' 1059 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1062 : (List.range' 1062 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1065 : (List.range' 1065 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1068 : (List.range' 1068 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1071 : (List.range' 1071 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1074 : (List.range' 1074 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart1077 : (List.range' 1077 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup4_3 : (List.range' 1035 45).all rawCheck=true :=
  (checked_append 1035 21 24
    (checked_append 1035 9 12
      (checked_append 1035 3 6
        rawPart1035
        (checked_append 1038 3 3 rawPart1038 rawPart1041))
      (checked_append 1044 6 6
        (checked_append 1044 3 3 rawPart1044 rawPart1047)
        (checked_append 1050 3 3 rawPart1050 rawPart1053)))
    (checked_append 1056 12 12
      (checked_append 1056 6 6
        (checked_append 1056 3 3 rawPart1056 rawPart1059)
        (checked_append 1062 3 3 rawPart1062 rawPart1065))
      (checked_append 1068 6 6
        (checked_append 1068 3 3 rawPart1068 rawPart1071)
        (checked_append 1074 3 3 rawPart1074 rawPart1077))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
