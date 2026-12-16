module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootGuardCorners
public import ConvexUnfolding.Nets.Tables.BeforeD2RootForest

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Uniqueness of a stopping corner reached through a root guard

Global cut connectivity links every helper to some corner of its own guard.
Were two different stopping corners connected internally to the root, all
three corners would be in that component. Its 71 vertices would require
at least 70 internal cut labels, contradicting the D3 bound of 69.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.MaskAdapter ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.G4
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

theorem unique_local_stop (x : W) (src : BinarySource.Source)
    (hp : BinarySource.parse x = some src) (mask : W) (hck : check (Labels.mesh x) mask = true)
    (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (hd : DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) mask)) :
    ∀ r s, stopB r = true → stopB s = true →
      Reach (guardLocalCut (srcN x) mask c) c r → Reach (guardLocalCut (srcN x) mask c) c s →
      r = s :=
  unique_guard_stop_of_connected (srcN x) mask (actual_cut_connected x src hp mask hck) c hc hd

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.unique_local_stop
