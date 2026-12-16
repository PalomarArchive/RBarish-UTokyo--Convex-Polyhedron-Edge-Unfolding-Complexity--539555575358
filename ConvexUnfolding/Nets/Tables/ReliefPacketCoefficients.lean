module
public import ConvexUnfolding.Nets.Tables.ReliefPacketNoCross

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The literal row coefficient from one homogeneous relief

Subtracting the flat field removes the three nominal bridge phases.
Both terms depend only on the footprint, the state and the unit hat.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase

theorem unit_increment (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (j : Nat) (hj : j<136) :
    rowValue P (heightsAt H (reliefUnit j 1)) nu O N e f g r+
      rowValue P reliefZero nu O N e f g r=
    rowValue P (heightsAt H reliefZero) nu O N e f g r+
      rowValue P (reliefResponse j) nu O N e f g r := by
  apply polarized_row P N hN e hP hd nu O _ _ _ _ (heightsAt H reliefZero) j hj 1
    (regionM_affine P (points_of_footprint P N hP) H reliefZero j hj (fun _ _ => rfl)) _ _ f g r hr
  · intro u v d
    simp only [d,height_unit H j hj,reliefZero]
    grind
  · intro c hc k
    exact ⟨bridge_unit P N e H j hj 1 c hc k,(bridge_response_zero P N e j hj c hc k).symm⟩

theorem coefficient_is_pure (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (a : Rat)
    (ha : a∈(compileRow P H nu O N e f g r).coefficients) :
    ∃ j, j<136 ∧ a=rowValue P (reliefResponse j) nu O N e f g r-
      rowValue P reliefZero nu O N e f g r := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have hlt := List.mem_range.mp hj
  refine ⟨j,hlt,?_⟩
  have hsign := nominal_no_linear P H N hN e hP hd nu O f g r hr j hlt
  have hinc := unit_increment P H N hN e hP hd nu O f g r hr j hlt
  dsimp only
  grind

#print axioms coefficient_is_pure
end ConvexUnfolding.SectionK.ReliefPackets
