module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check0_2016 : (List.range' 2016 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2032 : (List.range' 2032 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2048 : (List.range' 2048 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2064 : (List.range' 2064 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2080 : (List.range' 2080 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2096 : (List.range' 2096 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2112 : (List.range' 2112 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2128 : (List.range' 2128 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2144 : (List.range' 2144 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2160 : (List.range' 2160 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2176 : (List.range' 2176 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2192 : (List.range' 2192 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2208 : (List.range' 2208 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2224 : (List.range' 2224 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2240 : (List.range' 2240 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2256 : (List.range' 2256 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2272 : (List.range' 2272 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check0_2288 : (List.range' 2288 16).all (fun x => HingeIntegral.integerEdge x 0)=true := by decide +kernel
theorem edgeRegion0_2016 (x : Nat) (lo : 2016≤x) (hi : x<2304) : placedEdge x 0=true := by
  apply HingeIntegral.edge_sound x 0 (by omega)
  by_cases h2016 : x<2032
  · exact List.all_eq_true.mp check0_2016 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2032 : x<2048
  · exact List.all_eq_true.mp check0_2032 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2048 : x<2064
  · exact List.all_eq_true.mp check0_2048 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2064 : x<2080
  · exact List.all_eq_true.mp check0_2064 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2080 : x<2096
  · exact List.all_eq_true.mp check0_2080 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2096 : x<2112
  · exact List.all_eq_true.mp check0_2096 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2112 : x<2128
  · exact List.all_eq_true.mp check0_2112 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2128 : x<2144
  · exact List.all_eq_true.mp check0_2128 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2144 : x<2160
  · exact List.all_eq_true.mp check0_2144 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2160 : x<2176
  · exact List.all_eq_true.mp check0_2160 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2176 : x<2192
  · exact List.all_eq_true.mp check0_2176 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2192 : x<2208
  · exact List.all_eq_true.mp check0_2192 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2208 : x<2224
  · exact List.all_eq_true.mp check0_2208 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2224 : x<2240
  · exact List.all_eq_true.mp check0_2224 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2240 : x<2256
  · exact List.all_eq_true.mp check0_2240 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2256 : x<2272
  · exact List.all_eq_true.mp check0_2256 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h2272 : x<2288
  · exact List.all_eq_true.mp check0_2272 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check0_2288 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
