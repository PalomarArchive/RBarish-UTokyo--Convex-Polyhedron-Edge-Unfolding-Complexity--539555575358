module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check3_864 : (List.range' 864 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_880 : (List.range' 880 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_896 : (List.range' 896 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_912 : (List.range' 912 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_928 : (List.range' 928 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_944 : (List.range' 944 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_960 : (List.range' 960 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_976 : (List.range' 976 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_992 : (List.range' 992 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1008 : (List.range' 1008 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1024 : (List.range' 1024 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1040 : (List.range' 1040 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1056 : (List.range' 1056 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1072 : (List.range' 1072 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1088 : (List.range' 1088 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1104 : (List.range' 1104 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1120 : (List.range' 1120 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1136 : (List.range' 1136 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
theorem edgeRegion3_864 (x : Nat) (lo : 864≤x) (hi : x<1152) : placedEdge x 3=true := by
  apply HingeIntegral.edge_sound x 3 (by omega)
  by_cases h864 : x<880
  · exact List.all_eq_true.mp check3_864 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h880 : x<896
  · exact List.all_eq_true.mp check3_880 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h896 : x<912
  · exact List.all_eq_true.mp check3_896 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h912 : x<928
  · exact List.all_eq_true.mp check3_912 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h928 : x<944
  · exact List.all_eq_true.mp check3_928 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h944 : x<960
  · exact List.all_eq_true.mp check3_944 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h960 : x<976
  · exact List.all_eq_true.mp check3_960 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h976 : x<992
  · exact List.all_eq_true.mp check3_976 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h992 : x<1008
  · exact List.all_eq_true.mp check3_992 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1008 : x<1024
  · exact List.all_eq_true.mp check3_1008 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1024 : x<1040
  · exact List.all_eq_true.mp check3_1024 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1040 : x<1056
  · exact List.all_eq_true.mp check3_1040 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1056 : x<1072
  · exact List.all_eq_true.mp check3_1056 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1072 : x<1088
  · exact List.all_eq_true.mp check3_1072 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1088 : x<1104
  · exact List.all_eq_true.mp check3_1088 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1104 : x<1120
  · exact List.all_eq_true.mp check3_1104 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1120 : x<1136
  · exact List.all_eq_true.mp check3_1120 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check3_1136 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
