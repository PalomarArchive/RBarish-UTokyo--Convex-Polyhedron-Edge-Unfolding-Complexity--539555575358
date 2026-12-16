module

public import ConvexUnfolding.Nets.Tables.ReliefLookupRaw
public import ConvexUnfolding.Nets.Tables.ReliefTinyStarData
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProfile
public import ConvexUnfolding.Nets.Tables.ReliefWindingSlopeData

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The literal trees of `ReliefLookupRaw` agree with their tables

Generated. A tree of an array literal is compared with `FastTable.ofList` of
its list in one kernel evaluation. A tree of the values of a function is compared value by value,
in pieces of 64, and `FastTable.tab_eq` turns the check into an equality of functions.
-/

@[expose] public section

namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
open ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionK.ExteriorAtlas

/-- Entry `w` of the table behind `oiT`, read as the original lookup reads it. -/
def oiVal (w : Nat) : Int × Int :=
  originalInt w

set_option maxRecDepth 100000 in
private theorem oiT_c0 : (List.range' 0 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c1 : (List.range' 64 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c2 : (List.range' 128 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c3 : (List.range' 192 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c4 : (List.range' 256 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c5 : (List.range' 320 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c6 : (List.range' 384 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c7 : (List.range' 448 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c8 : (List.range' 512 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c9 : (List.range' 576 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c10 : (List.range' 640 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c11 : (List.range' 704 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c12 : (List.range' 768 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c13 : (List.range' 832 64).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem oiT_c14 : (List.range' 896 5).all
    (fun i => decide (FastTable.get (0,0) oiT i = oiVal i))=true := by
  decide +kernel

theorem oiT_tab : (fun w => if w<901 then FastTable.get (0,0) oiT w else oiVal w)=oiVal :=
  FastTable.tab_eq oiVal 901 (0,0) oiT (by
    rw [List.range_eq_range']
    exact (FastTable.join _ 0 896 5 (FastTable.join _ 0 832 64 (FastTable.join _ 0 768 64 (FastTable.join _ 0 704 64 (FastTable.join _ 0 640 64 (FastTable.join _ 0 576 64 (FastTable.join _ 0 512 64 (FastTable.join _ 0 448 64 (FastTable.join _ 0 384 64 (FastTable.join _ 0 320 64 (FastTable.join _ 0 256 64 (FastTable.join _ 0 192 64 (FastTable.join _ 0 128 64 (FastTable.join _ 0 64 64 oiT_c0 oiT_c1) oiT_c2) oiT_c3) oiT_c4) oiT_c5) oiT_c6) oiT_c7) oiT_c8) oiT_c9) oiT_c10) oiT_c11) oiT_c12) oiT_c13) oiT_c14))

set_option maxRecDepth 1000000 in
theorem h0T_eq : h0T = FastTable.ofList (ConvexUnfolding.SectionH.FixedSupport.Cert.vtab.map fun r => r.h0.val) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem gT_eq : gT = FastTable.ofList (ConvexUnfolding.SectionH.FixedSupport.Cert.vtab.map fun r => r.g.val) := by decide +kernel

set_option maxRecDepth 1000000 in
theorem oldFaceT_eq : oldFaceT = FastTable.ofList ConvexUnfolding.SectionK.ReliefPackets.Tiny.oldFaceCode.toList := by decide +kernel

set_option maxRecDepth 1000000 in
theorem oldVertexT_eq : oldVertexT = FastTable.ofList ConvexUnfolding.SectionK.ReliefPackets.Tiny.oldVertexCode.toList := by decide +kernel

end ConvexUnfolding.SectionK.ReliefPackets.Winding.Lookup
