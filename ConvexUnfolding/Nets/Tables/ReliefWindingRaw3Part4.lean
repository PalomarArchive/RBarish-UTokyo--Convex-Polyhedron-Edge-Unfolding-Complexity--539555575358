module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRawFast
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Raw gradients of exterior faces 855 through 899
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

set_option maxRecDepth 16000 in
private theorem rawPart855 : (List.range' 855 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart858 : (List.range' 858 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart861 : (List.range' 861 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart864 : (List.range' 864 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart867 : (List.range' 867 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart870 : (List.range' 870 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart873 : (List.range' 873 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart876 : (List.range' 876 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart879 : (List.range' 879 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart882 : (List.range' 882 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart885 : (List.range' 885 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart888 : (List.range' 888 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart891 : (List.range' 891 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart894 : (List.range' 894 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel
set_option maxRecDepth 16000 in
private theorem rawPart897 : (List.range' 897 3).all rawCheck=true := by rw [← Winding.Lookup.rawCheckF_eq]; decide +kernel

theorem rawGroup3_4 : (List.range' 855 45).all rawCheck=true :=
  (checked_append 855 21 24
    (checked_append 855 9 12
      (checked_append 855 3 6
        rawPart855
        (checked_append 858 3 3 rawPart858 rawPart861))
      (checked_append 864 6 6
        (checked_append 864 3 3 rawPart864 rawPart867)
        (checked_append 870 3 3 rawPart870 rawPart873)))
    (checked_append 876 12 12
      (checked_append 876 6 6
        (checked_append 876 3 3 rawPart876 rawPart879)
        (checked_append 882 3 3 rawPart882 rawPart885))
      (checked_append 888 6 6
        (checked_append 888 3 3 rawPart888 rawPart891)
        (checked_append 894 3 3 rawPart894 rawPart897))))

end ConvexUnfolding.SectionK.ReliefPackets.Winding
