module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegerSound
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 16000 in
theorem check5_1152 : (List.range' 1152 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1168 : (List.range' 1168 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1184 : (List.range' 1184 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1200 : (List.range' 1200 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1216 : (List.range' 1216 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1232 : (List.range' 1232 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1248 : (List.range' 1248 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1264 : (List.range' 1264 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1280 : (List.range' 1280 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1296 : (List.range' 1296 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1312 : (List.range' 1312 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1328 : (List.range' 1328 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1344 : (List.range' 1344 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1360 : (List.range' 1360 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1376 : (List.range' 1376 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1392 : (List.range' 1392 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1408 : (List.range' 1408 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
set_option maxRecDepth 16000 in
theorem check5_1424 : (List.range' 1424 16).all (fun x => HingeIntegral.integerEdge x 5)=true := by decide +kernel
theorem edgeRegion5_1152 (x : Nat) (lo : 1152≤x) (hi : x<1440) : placedEdge x 5=true := by
  apply HingeIntegral.edge_sound x 5 (by omega)
  by_cases h1152 : x<1168
  · exact List.all_eq_true.mp check5_1152 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1168 : x<1184
  · exact List.all_eq_true.mp check5_1168 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1184 : x<1200
  · exact List.all_eq_true.mp check5_1184 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1200 : x<1216
  · exact List.all_eq_true.mp check5_1200 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1216 : x<1232
  · exact List.all_eq_true.mp check5_1216 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1232 : x<1248
  · exact List.all_eq_true.mp check5_1232 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1248 : x<1264
  · exact List.all_eq_true.mp check5_1248 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1264 : x<1280
  · exact List.all_eq_true.mp check5_1264 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1280 : x<1296
  · exact List.all_eq_true.mp check5_1280 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1296 : x<1312
  · exact List.all_eq_true.mp check5_1296 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1312 : x<1328
  · exact List.all_eq_true.mp check5_1312 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1328 : x<1344
  · exact List.all_eq_true.mp check5_1328 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1344 : x<1360
  · exact List.all_eq_true.mp check5_1344 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1360 : x<1376
  · exact List.all_eq_true.mp check5_1360 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1376 : x<1392
  · exact List.all_eq_true.mp check5_1376 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1392 : x<1408
  · exact List.all_eq_true.mp check5_1392 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  by_cases h1408 : x<1424
  · exact List.all_eq_true.mp check5_1408 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  exact List.all_eq_true.mp check5_1424 x (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
