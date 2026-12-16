module
public import ConvexUnfolding.Nets.Tables.SaturationPieces
public import ConvexUnfolding.Nets.Tables.SaturationWindowPairs

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Selected edges inside the upper, lower and full source-free regions
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData

inductive Region
  | upper | lower | exterior

def Region.window : Region → Nat × Nat
  | .upper => (0,561)
  | .lower => (561,1236)
  | .exterior => (0,1797)

def Region.faces : Region → List Nat
  | .upper => pyUpper
  | .lower => pyLower
  | .exterior => pyAll

def Region.guardEdges : Region → List (List Nat)
  | .upper => guardIds.take 4
  | .lower => guardIds.drop 4
  | .exterior => guardIds

def Region.baselineEdges : Region → List (List Nat)
  | .lower => []
  | _ => baselineIds

def Region.interfaceEdges : Region → List Nat
  | .upper => [2,3,4,14,15,16,25,26,27,28,48,308]
  | .lower => [79,80,146,147,199,232,233,278,335,336,1066,1067,1068,1092,1127]
  | .exterior => [2,3,4,14,15,16,25,26,27,28,46,47,48,79,80,113,146,
      147,184,199,229,232,233,276,278,308,335,336,1066,1067,1068,1092,1127]

def Region.edges : Region → Nat
  | .upper => 558
  | .lower => 1230
  | .exterior => 1794

def Region.parts (a : Region) :=
  a.interfaceEdges :: (a.guardEdges ++ a.baselineEdges)

set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

theorem regionFaces (a : Region) : windowFaces a.window = a.faces := by
  cases a <;> decide +kernel

theorem regionIndices (a : Region) : mergePieces a.parts = windowIds a.window := by
  rw [show windowIds = windowIdsP from rfl, windowIdsP_eq]
  cases a <;> decide +kernel

theorem regionInterfaces (a : Region) : ∀ i ∈ a.interfaceEdges, i ∈ requiredIds := by
  cases a <;> decide +kernel

theorem region_guards (a : Region) : ∀ ids ∈ a.guardEdges, ids∈guardIds := by
  cases a with
  | upper => exact fun _ h => List.mem_of_mem_take h
  | lower => exact fun _ h => List.mem_of_mem_drop h
  | exterior => exact fun _ h => h

theorem region_baselines (a : Region) : ∀ ids ∈ a.baselineEdges, ids∈baselineIds := by
  cases a with
  | upper => exact fun _ h => h
  | lower => simp [Region.baselineEdges]
  | exterior => exact fun _ h => h

theorem sum_charges {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x∈xs, f x=k) : (xs.map f).sum=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      h x (by simp),ih (fun a ha => h a (by simp [ha])),Nat.add_comm]

theorem region_edge_count (a : Region) (e : List Bool)
    (hreq : ∀ i ∈ requiredIds, bit e i=true)
    (hg : ∀ ids ∈ guardIds, ids.countP (bit e)=135)
    (hb : ∀ ids ∈ baselineIds, ids.countP (bit e)=2) :
    (pySel e a.faces).length = a.edges := by
  have hI := List.Perm.countP_eq (bit e) (mergePieces_perm a.parts)
  rw [regionIndices, List.countP_flatten,Region.parts,List.map_cons,List.map_append,
    List.sum_cons,List.sum_append] at hI
  have hreq' : a.interfaceEdges.countP (bit e)=a.interfaceEdges.length :=
    List.countP_eq_length.mpr (fun i hi => hreq i (regionInterfaces a i hi))
  rw [hreq',sum_charges _ _ 135 (fun ids hi => hg ids (region_guards a ids hi)),
    sum_charges _ _ 2 (fun ids hi => hb ids (region_baselines a ids hi))] at hI
  rw [←regionFaces,retained_window,hI]
  cases a <;> decide +kernel

#print axioms region_edge_count
end ConvexUnfolding.SectionK.Saturation
