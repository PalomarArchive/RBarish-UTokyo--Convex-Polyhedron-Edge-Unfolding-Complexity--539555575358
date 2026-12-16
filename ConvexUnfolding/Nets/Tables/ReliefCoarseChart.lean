module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseRotation
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineData
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coarse and actual slopes on an arbitrary decoded exterior chart
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcT srcN)
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

theorem lift_cap (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (K : Nat → Rat) (m : Rat) (hm : 0≤m) (q : Nat) (hq : q<1797)
    (hk : Box (gradient rawPoint K (F0 q)) m) :
    Box (capG P (templateLift N K) N (layoutOf P N e) q) (m*(3/2)) := by
  obtain ⟨j,hj⟩ := actual_chart_gradient P (templateLift N K) N e hP hd q hq
  simp only [templateLift_shift] at hj
  rw [hj]
  exact rotate_coarse_box j _ _ hm hk

theorem cap_add_scaled (P : Nat → Q2) (H K : Nat → Rat) (N : Nat) (e : W) (q : Nat) (s : Rat) :
    let G := fun A => capG P A N (layoutOf P N e) q
    G (fun w => H w+s*K w)=add2 (G H) (scale2 s (G K)) :=
  Registered.gradient_affine _ _ _ _ _

#print axioms lift_cap
end ConvexUnfolding.SectionK.ReliefPackets
