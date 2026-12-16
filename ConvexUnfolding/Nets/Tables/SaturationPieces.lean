module
public import ConvexUnfolding.Nets.Exterior.DecodePython
public import ConvexUnfolding.Nets.Tables.SaturationIndices

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The guard, baseline and compulsory edge partition

These source-free edge positions refer to the original sorted exterior labels.
The checks use the chunked incidences, which are bound to the original lists.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000

theorem guardWindows_faces : guardWindows.map windowFaces = pyGuardFaces := by decide +kernel
theorem baselineWindows_faces : baselineWindows.map windowFaces = pyBaselineFaces := by decide +kernel

theorem retained_window (e : List Bool) (w : Nat × Nat) :
    (pySel e (windowFaces w)).length = (windowIds w).countP (bit e) := by
  change (pySel e (windowFaces w)).length =
    ((List.range 2697).filter (fun i =>
      !isPortB (lk 64 CE (0,0) i) && inWindow w (lk 64 CI (0,0) i).1 &&
        inWindow w (lk 64 CI (0,0) i).2)).countP (bit e)
  unfold pySel
  rw [List.length_filterMap_eq_countP,List.countP_filter]
  apply List.countP_congr
  intro i _
  simp only [window_contains,lkE,lkI]
  cases bit e i <;> cases isPortB (E0 i) <;>
    cases inWindow w (I0 i).1 <;> cases inWindow w (I0 i).2 <;> rfl

theorem requiredIds_labels : pyRequired.map (fun d => extEdgesLit.idxOf d) = requiredIds := by decide +kernel

#print axioms retained_window
end ConvexUnfolding.SectionK.Saturation
