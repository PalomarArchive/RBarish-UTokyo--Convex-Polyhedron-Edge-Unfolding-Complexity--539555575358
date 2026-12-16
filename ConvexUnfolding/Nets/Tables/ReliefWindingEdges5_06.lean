module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check5_1728 : (List.range' 1728 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1744 : (List.range' 1744 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1760 : (List.range' 1760 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1776 : (List.range' 1776 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1792 : (List.range' 1792 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1808 : (List.range' 1808 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1824 : (List.range' 1824 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1840 : (List.range' 1840 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1856 : (List.range' 1856 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1872 : (List.range' 1872 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1888 : (List.range' 1888 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1904 : (List.range' 1904 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1920 : (List.range' 1920 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1936 : (List.range' 1936 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1952 : (List.range' 1952 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1968 : (List.range' 1968 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1984 : (List.range' 1984 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_2000 : (List.range' 2000 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
theorem edgeRegion5_1728 (x : Nat) (lo : 1728≤x) (hi : x<2016) : placedEdge x 5=true := by
  apply HingeIntegral.edge_sound x 5 (by omega)
  by_cases h1728 : x<1744
  · exact List.all_eq_true.mp check5_1728 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1744 : x<1760
  · exact List.all_eq_true.mp check5_1744 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1760 : x<1776
  · exact List.all_eq_true.mp check5_1760 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1776 : x<1792
  · exact List.all_eq_true.mp check5_1776 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1792 : x<1808
  · exact List.all_eq_true.mp check5_1792 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1808 : x<1824
  · exact List.all_eq_true.mp check5_1808 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1824 : x<1840
  · exact List.all_eq_true.mp check5_1824 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1840 : x<1856
  · exact List.all_eq_true.mp check5_1840 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1856 : x<1872
  · exact List.all_eq_true.mp check5_1856 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1872 : x<1888
  · exact List.all_eq_true.mp check5_1872 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1888 : x<1904
  · exact List.all_eq_true.mp check5_1888 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1904 : x<1920
  · exact List.all_eq_true.mp check5_1904 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1920 : x<1936
  · exact List.all_eq_true.mp check5_1920 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1936 : x<1952
  · exact List.all_eq_true.mp check5_1936 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1952 : x<1968
  · exact List.all_eq_true.mp check5_1952 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1968 : x<1984
  · exact List.all_eq_true.mp check5_1968 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1984 : x<2000
  · exact List.all_eq_true.mp check5_1984 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check5_2000 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
