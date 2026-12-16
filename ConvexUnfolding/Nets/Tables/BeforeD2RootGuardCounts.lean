module
public import ConvexUnfolding.Nets.Tables.DecodeBeforeD2
public import ConvexUnfolding.Nets.Fibers.MaskCuts
public import ConvexUnfolding.Nets.Fibers.Lemma43
public import ConvexUnfolding.Nets.Exterior.PyBlueprintData
public import ConvexUnfolding.Util.FastTable

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Cut-edge budget inside each of the three root guards

A root guard has 204 labels touching its helpers. Every dual edge counted
by D3 lies among them; D3 uses 135 for retained adjacency of the 137 faces.
Thus at most 69 helper edges remain cut.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.G4
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

def guardLocalCut (N : Nat) (mask : List Bool) (c u v : Nat) : Prop :=
  Kmask N mask u v ∧ (isHelper (guardOf c) u = true ∨ isHelper (guardOf c) v = true)

theorem guardLocalCut_symm (N : Nat) (mask : List Bool) (c u v : Nat)
    (h : guardLocalCut N mask c u v) : guardLocalCut N mask c v u :=
  ⟨Kmask_symm N mask u v h.1, h.2.symm⟩

def rootGuardTouches (c : Nat) (p : Nat × Nat) : Bool :=
  isHelper (guardOf c) p.1 || isHelper (guardOf c) p.2

private def faceIn (c q : Nat) : Bool :=
  let f := lk 64 CF (0,0,0) q
  decide (q < 1797) && guardVerts (guardOf c) f.1 &&
    guardVerts (guardOf c) f.2.1 && guardVerts (guardOf c) f.2.2

private theorem faceIn_eq (c q : Nat) : faceIn c q = inGuard (guardOf c) q := by
  simp only [faceIn, inGuard, lkF]

private def localData (c : Nat) : Bool :=
  ((List.range 2697).countP (fun k => rootGuardTouches c (lk 64 CE (0,0) k)) == 204) &&
  ((List.range 1797).countP (faceIn c) == 137) &&
  (List.range 2697).all (fun k =>
    !(!isPortB (lk 64 CE (0,0) k) && faceIn c (lk 64 CI (0,0) k).1 &&
      faceIn c (lk 64 CI (0,0) k).2) || rootGuardTouches c (lk 64 CE (0,0) k))

/-- The edge and incidence of every label position. -/
private def edgePairs : List ((Nat × Nat) × (Nat × Nat)) := extEdgesLit.zip incLit

private theorem edgePairs_eq :
    (List.range 2697).map (fun k => (lk 64 CE (0,0) k, lk 64 CI (0,0) k)) = edgePairs := by
  have h1 := lengths_ok.1
  have h2 := lengths_ok.2.1
  apply List.ext_getElem
  · simp [edgePairs, h1, h2]
  · intro i hi _
    simp only [List.length_map, List.length_range] at hi
    simp [edgePairs, lkE, lkI, E0_eq, I0_eq, List.getD_eq_getElem?_getD, hi, h1, h2]

/-- The faces, read once from the chunked face table. -/
private def facesL : List Tri := CFLit.flatten

set_option maxRecDepth 100000 in
private theorem facesL_eq : (List.range 1797).map (lk 64 CF (0,0,0)) = facesL := by
  decide +kernel

/-- `faceIn` of a face in range, given the face. -/
private def faceInG (c : Nat) (f : Tri) : Bool :=
  guardVerts (guardOf c) f.1 && guardVerts (guardOf c) f.2.1 && guardVerts (guardOf c) f.2.2

private theorem faceIn_range (c : Nat) :
    (List.range 1797).map (faceIn c) = facesL.map (faceInG c) := by
  rw [← facesL_eq, List.map_map]
  apply List.map_congr_left
  intro q hq
  have h : q < 1797 := List.mem_range.mp hq
  simp [faceIn, faceInG, h, Bool.and_assoc]

/-- `faceIn c`, tabulated over the faces in a tree built once per declaration. -/
private def faceInT (c q : Nat) : Bool :=
  FastTable.get false (FastTable.ofList (facesL.map (faceInG c))) q

private theorem faceInT_eq (c q : Nat) : faceInT c q = faceIn c q := by
  unfold faceInT
  rw [← faceIn_range, FastTable.get_ofList, FastTable.getD_eq, List.getElem?_map]
  by_cases h : q < 1797
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [faceIn, h]

/-- `localData`, over the precomputed edge and face lists. -/
private def localDataF (c : Nat) : Bool :=
  ((edgePairs.map Prod.fst).countP (rootGuardTouches c) == 204) &&
  (facesL.countP (faceInG c) == 137) &&
  edgePairs.all (fun pr =>
    !(!isPortB pr.1 && faceInT c pr.2.1 && faceInT c pr.2.2) || rootGuardTouches c pr.1)

private theorem countP_faces (c : Nat) :
    facesL.countP (faceInG c) = (List.range 1797).countP (faceIn c) := by
  have h := congrArg (List.countP id) (faceIn_range c)
  simp only [List.countP_map, Function.id_comp] at h
  exact h.symm

private theorem localDataF_eq (c : Nat) : localDataF c = localData c := by
  unfold localDataF localData
  rw [countP_faces]
  simp only [faceInT_eq, ← edgePairs_eq, List.map_map, List.countP_map, List.all_map]
  rfl

private theorem localData0 : localData 0 = true := by rw [← localDataF_eq]; decide +kernel
private theorem localData1 : localData 1 = true := by rw [← localDataF_eq]; decide +kernel
private theorem localData2 : localData 2 = true := by rw [← localDataF_eq]; decide +kernel

def guardCutPairs (c : Nat) (e : List Bool) : List (Nat × Nat) :=
  ((List.range 2697).filter (fun k => rootGuardTouches c (E0 k) && !bit e k)).map E0

private theorem cut_keep_count (L : List Nat) (p b : Nat → Bool) :
    L.countP (fun k => p k && !b k) + L.countP (fun k => p k && b k) = L.countP p := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> cases hb : b a <;>
      simp only [List.countP_cons, hp, hb, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem guardCutPairs_budget (N c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (e : List Bool)
    (hd : DecodeBeforeD2 N e) : (guardCutPairs c e).length ≤ 69 := by
  have dat : localData c = true := by
    rcases hc with rfl | rfl | rfl
    · exact localData0
    · exact localData1
    · exact localData2
  have faces : faceIn c = inGuard (guardOf c) := funext (faceIn_eq c)
  unfold localData at dat
  simp only [lkE, lkI, faces, Bool.and_eq_true, beq_iff_eq] at dat
  obtain ⟨⟨htotal, hfaces⟩, hSel⟩ := dat
  have hgm : guardOf c ∈ FixedGuardData.guards := by
    have hci : c < FixedGuardData.guards.length := by change c<13; omega
    unfold guardOf
    rw [←List.getElem_eq_getD (h:=hci)]
    exact List.getElem_mem hci
  have hD3 := List.all_eq_true.mp hd.2.2.1 (guardOf c) hgm
  simp only [beq_iff_eq] at hD3
  let V := inGuard (guardOf c)
  have hkeep : (selEdges N e V).length = 135 := by
    unfold treeParts at hD3
    simp only at hD3
    split at hD3
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have htwo := Option.some.inj hD3
      change (selEdges N e (inGuard (guardOf c))).length = 135
      omega
    · simp at hD3
  have hle : (selEdges N e V).length ≤
      (List.range 2697).countP (fun k => rootGuardTouches c (E0 k) && bit e k) := by
    unfold selEdges
    rw [List.length_filterMap_eq_countP]
    apply List.countP_mono_left
    intro k hk hs
    split at hs
    · next h =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hb, hn⟩, hl⟩, hr⟩ := h
      have hnp := nonport_of_ne N k (List.mem_range.mp hk) (isPortIdx_false N hn)
      rw [locEnds_nonport N k (List.mem_range.mp hk) hnp] at hl hr
      have hrow := List.all_eq_true.mp hSel k hk
      change inGuard (guardOf c) (I0 k).1 = true at hl
      change inGuard (guardOf c) (I0 k).2 = true at hr
      simp only [hnp, hl, hr, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_or] at hrow
      simp [hrow, hb]
    · simp at hs
  have hsum := cut_keep_count (List.range 2697) (fun k => rootGuardTouches c (E0 k)) (bit e)
  unfold guardCutPairs
  rw [List.length_map, ← List.countP_eq_length_filter]
  omega

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.guardCutPairs_budget
