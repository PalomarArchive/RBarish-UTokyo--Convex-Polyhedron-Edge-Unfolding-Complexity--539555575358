module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootGuardStop
public import ConvexUnfolding.Nets.Tables.BeforeD2RootCrosscutCore
public import ConvexUnfolding.Nets.Fibers.H2FromRoots

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A stop-free descendant component for each actual root, before D2

An owned source cannot lead to another root. A baseline spoke incident to
the root ends at a vertex with at most one cut neighbour by D4. D1 leaves
the own-guard helpers as the remaining route from the root to the stopping
set. Every such route first meets the unique stopping corner of the local
cut component. Removing the first edge toward this corner disconnects it.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.MaskAdapter ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.G4
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

/-- The three hypotheses in the inherited H1Root predicate follow from an
accepted mask, the partial decoder and its source owner word. -/
theorem actual_root_crosscut (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x = some src) (mask : W) (hck : check (Labels.mesh x) mask = true)
    (o : List Nat) (h3 : ThreeRootCut (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask))
    (ho : IsOwnerWord (srcN x) (srcPart (3*srcN x) (srcPos (srcN x)) mask) o)
    (hd : DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) mask))
    (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    ∃ y, Kmask (srcN x) mask c y ∧ HR.H1Root (srcN x) mask c y ∧ y ∈ candidates c := by
  exact root_crosscut_components (srcN x) mask o h3 ho hd
    (actual_cut_edge_acyclic x src hp mask hck) c hc (unique_local_stop x src hp mask hck c hc hd)
    (cut_root_reaches_stop x src hp mask hck c hc)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.actual_root_crosscut
