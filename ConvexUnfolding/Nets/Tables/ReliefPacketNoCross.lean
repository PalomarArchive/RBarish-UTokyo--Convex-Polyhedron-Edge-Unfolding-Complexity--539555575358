module
public import ConvexUnfolding.Nets.Tables.ReliefPacketPolarization
public import ConvexUnfolding.Nets.Heights.Quadratic
public import ConvexUnfolding.Nets.Heights.Bridges
public import ConvexUnfolding.Nets.Validation.DistinctFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# No linear or mixed relief terms on a decoded contact row

A sign change polarizes the base height against one newborn height.
For two distinct births the earlier response is affine on the later
star. Both identities follow from the same common-corner displacement.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode

theorem height_unit (H : Nat → Rat) (j : Nat) (hj : j<136) (s : Rat) (v : Nat) :
    heightsAt H (reliefUnit j s) v=heightsAt H reliefZero v+s*reliefResponse j v := by
  rw [heightsAt_expand,psum_eq_single 136 j _ hj (fun k _ hk => by simp [reliefUnit,hk,Rat.zero_mul])]
  simp [reliefUnit]

theorem height_pair (H : Nat → Rat) (i j : Nat) (hi : i<136) (hj : j<136) (hij : i≠j)
    (v : Nat) : heightsAt H (reliefPair i j) v=
      heightsAt H reliefZero v+(reliefResponse i v+reliefResponse j v) := by
  rw [heightsAt_expand,psum_eq_pair 136 i j _ hi hj hij
    (fun k _ hki hkj => by simp [reliefPair,hki,hkj,Rat.zero_mul])]
  simp [reliefPair,Rat.one_mul]

theorem bridge_unit (P : Nat → Q2) (N : Nat) (e : W) (H : Nat → Rat)
    (j : Nat) (hj : j<136) (s : Rat) (i : Nat) (hi : i<3) (k : Fin 3) :
    nominalHeight P (heightsAt H (reliefUnit j s)) N e (bridgeFace i) k=
      nominalHeight P (heightsAt H reliefZero) N e (bridgeFace i) k := by
  let w := lorig N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) (bridgeFace i)) k.val)
  change heightsAt H (reliefUnit j s) w=heightsAt H reliefZero w
  have hz : reliefResponse j w=0 := bridge_response_zero P N e j hj i hi k
  rw [height_unit H j hj s w,hz,Rat.mul_zero,Rat.add_zero]

theorem bridge_pair (P : Nat → Q2) (N : Nat) (e : W) (H : Nat → Rat)
    (i j : Nat) (hi : i<136) (hj : j<136) (hij : i≠j) (c : Nat) (hc : c<3) (k : Fin 3) :
    nominalHeight P (heightsAt H (reliefPair i j)) N e (bridgeFace c) k=
      nominalHeight P (heightsAt H reliefZero) N e (bridgeFace c) k := by
  let w := lorig N (layoutOf P N e) (HGT.corner (lface (layoutOf P N e) (bridgeFace c)) k.val)
  change heightsAt H (reliefPair i j) w=heightsAt H reliefZero w
  have ha : reliefResponse i w=0 := bridge_response_zero P N e i hi c hc k
  have hb : reliefResponse j w=0 := bridge_response_zero P N e j hj c hc k
  rw [height_pair H i j hi hj hij w,ha,hb,Rat.add_zero,Rat.add_zero]

theorem nominal_no_linear (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (j : Nat) (hj : j<136) :
    rowValue P (heightsAt H (reliefUnit j 1)) nu O N e f g r=
      rowValue P (heightsAt H (reliefUnit j (-1))) nu O N e f g r := by
  let B := heightsAt H reliefZero
  have h := polarized_row P N hN e hP hd nu O (heightsAt H (reliefUnit j 1)) B B
    (heightsAt H (reliefUnit j (-1))) B j hj 2
    (regionM_affine P (points_of_footprint P N hP) H reliefZero j hj (fun _ _ => rfl))
    (by intro u v d; simp only [d,height_unit H j hj,B]; grind)
    (fun c hc k => ⟨bridge_unit P N e H j hj 1 c hc k,(bridge_unit P N e H j hj (-1) c hc k).symm⟩)
    f g r hr
  grind

theorem nominal_no_cross_ordered (P : Nat → Q2) (H : Nat → Rat) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (i j : Nat) (hij : i<j) (hj : j<136) :
    rowValue P (heightsAt H (reliefPair i j)) nu O N e f g r+
      rowValue P (heightsAt H reliefZero) nu O N e f g r=
    rowValue P (heightsAt H (reliefUnit i 1)) nu O N e f g r+
      rowValue P (heightsAt H (reliefUnit j 1)) nu O N e f g r := by
  have hi := Nat.lt_trans hij hj
  have hdif : i≠j := by omega
  apply polarized_row P N hN e hP hd nu O _ _ _ _ (reliefResponse i) j hj 1
    (regionM_affine P (points_of_footprint P N hP) reliefZero (reliefUnit i 1) j hj
      (fun k hk => by simp [reliefUnit,show k≠i by omega]))
    _ _ f g r hr
  · intro u v d
    simp only [d,height_pair H i j hi hj hdif,height_unit H i hi,height_unit H j hj]
    grind
  · intro c hc k
    exact ⟨(bridge_pair P N e H i j hi hj hdif c hc k).trans (bridge_unit P N e H i hi 1 c hc k).symm,
      (bridge_unit P N e H j hj 1 c hc k).symm⟩

theorem noCross_valid (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    NoCrossTerms x := by
  intro o ho e _ hd _ f g r hr
  have hP := footprintVtab x src hx o ho
  have hN := Val.srcN_pos x src hx
  constructor
  · exact nominal_no_linear _ _ _ hN e hP hd _ _ f g r hr
  · intro i j hi hj hn
    by_cases hij : i<j
    · exact nominal_no_cross_ordered _ _ _ hN e hP hd _ _ f g r hr i j hij hj
    · have h := nominal_no_cross_ordered (refP o) (refH o) _ hN e hP hd nuC circumC f g r hr
        j i (by omega) hi
      have he : reliefPair j i=reliefPair i j := by funext k; simp only [reliefPair,or_comm]
      rw [he] at h
      grind

#print axioms noCross_valid
end ConvexUnfolding.SectionK.ReliefPackets
