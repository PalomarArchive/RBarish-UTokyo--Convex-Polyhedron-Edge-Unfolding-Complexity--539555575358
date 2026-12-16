module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check3_1440 : (List.range' 1440 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1456 : (List.range' 1456 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1472 : (List.range' 1472 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1488 : (List.range' 1488 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1504 : (List.range' 1504 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1520 : (List.range' 1520 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1536 : (List.range' 1536 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1552 : (List.range' 1552 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1568 : (List.range' 1568 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1584 : (List.range' 1584 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1600 : (List.range' 1600 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1616 : (List.range' 1616 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1632 : (List.range' 1632 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1648 : (List.range' 1648 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1664 : (List.range' 1664 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1680 : (List.range' 1680 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1696 : (List.range' 1696 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check3_1712 : (List.range' 1712 16).all (fun x => HingeIntegral.integerEdge x 3)=true := by decide +kernel
theorem edgeRegion3_1440 (x : Nat) (lo : 1440≤x) (hi : x<1728) : placedEdge x 3=true := by
  apply HingeIntegral.edge_sound x 3 (by omega)
  by_cases h1440 : x<1456
  · exact List.all_eq_true.mp check3_1440 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1456 : x<1472
  · exact List.all_eq_true.mp check3_1456 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1472 : x<1488
  · exact List.all_eq_true.mp check3_1472 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1488 : x<1504
  · exact List.all_eq_true.mp check3_1488 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1504 : x<1520
  · exact List.all_eq_true.mp check3_1504 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1520 : x<1536
  · exact List.all_eq_true.mp check3_1520 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1536 : x<1552
  · exact List.all_eq_true.mp check3_1536 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1552 : x<1568
  · exact List.all_eq_true.mp check3_1552 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1568 : x<1584
  · exact List.all_eq_true.mp check3_1568 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1584 : x<1600
  · exact List.all_eq_true.mp check3_1584 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1600 : x<1616
  · exact List.all_eq_true.mp check3_1600 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1616 : x<1632
  · exact List.all_eq_true.mp check3_1616 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1632 : x<1648
  · exact List.all_eq_true.mp check3_1632 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1648 : x<1664
  · exact List.all_eq_true.mp check3_1648 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1664 : x<1680
  · exact List.all_eq_true.mp check3_1664 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1680 : x<1696
  · exact List.all_eq_true.mp check3_1680 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1696 : x<1712
  · exact List.all_eq_true.mp check3_1696 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check3_1712 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
