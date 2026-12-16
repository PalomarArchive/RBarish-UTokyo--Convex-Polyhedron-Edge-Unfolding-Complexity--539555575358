module
public import ConvexUnfolding.Nets.Tables.ReliefPacketPropagation
public import ConvexUnfolding.Nets.TheoremT.ExteriorActualRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Lattice values and bounds of the literal classifier directions
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

theorem emitted_axis_box (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) : VectorBox latticeDen 16 r.2.2 := by
  obtain ⟨hf,hg,hc⟩ := isRow_classifier P N e f g r hr
  obtain ⟨_,_,_,ha⟩ := classify_row_support _ _ r hc
  obtain ⟨c,hc,rfl'⟩ := List.mem_map.mp ha
  have hh := (List.mem_filter.mp hc).1
  obtain ⟨t,ht,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨k,hk,hh⟩ := List.mem_flatMap.mp hh
  obtain ⟨sg,hsg,eq⟩ := List.mem_map.mp hh
  have hcorner (z : Nat) (hz : z<1797) (i : Nat) (hi : i<3) :
      VectorBox latticeDen 8 ((layoutTri P N e z).getD i (0,0)) := by
    let a : Fin 3 := ⟨i,hi⟩
    have h := nominal_corner_box P N e hP z hz a
    rwa [←nominal_corner_table,located_corner] at h
  have hv (i : Nat) (hi : i<3) : VectorBox latticeDen 8 (t.getD i (0,0)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl
    · exact hcorner f hf i hi
    · exact hcorner g hg i hi
  have hk3 : k<3 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
  have he := vector_sub (hv ((k+1)%3) (Nat.mod_lt _ (by decide))) (hv k hk3)
  rw [show (8:Rat)+8=16 by decide +kernel] at he
  rw [←rfl',←eq]
  change VectorBox latticeDen 16 (scale2 sg _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hsg
  rcases hsg with rfl|rfl
  · simpa only [VectorBox,scale2,sub2,Rat.neg_mul,Rat.one_mul] using And.intro he.1.neg he.2.neg
  · simpa only [VectorBox,scale2,sub2,Rat.one_mul] using he

theorem emitted_row_box (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N)
    (hd : SectionH.CountingExterior.ExteriorDecode.decode N e=true)
    (D M : Rat) (hG : ∀ q, q<1797 → VectorBox D M (capG P H N (layoutOf P N e) q))
    (hroot : ∀ i, i<3 → PairBound D M 1 (nominalPair P H nu O N e (bridgeFace i)))
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    ScalarBox (latticeDen*((2*D*D)*latticeDen)) (4000000*M*M) (rowValue P H nu O N e f g r) := by
  have value (q : Nat) (hq : q<1797) (a : Nat) (ha : a<3) :
      VectorBox ((2*D*D)*latticeDen) (60000*M*M) (nominalValue P H nu O N e q a) := by
    let L := layoutOf P N e
    let p := tableCorner P N e q ⟨a,ha⟩
    let k := nominalPair P H nu O N e q
    have hpt := nominal_corner_box P N e hP q hq ⟨a,ha⟩
    have hb := nominal_pair_bound P H nu O N hN e hP hd D M hG hroot q hq
    have hp' := vector_scale hb.1 (vector_J hpt)
    have hval := vector_add (vector_strain (hG q hq) hpt) (vector_add hb.2 hp')
    have hsame : nominalValue P H nu O N e q a=rigidAt (capG P H N L q) k p := by
      change valueOf P H nu O N e q a=_
      unfold valueOf
      rw [triList_getD_corner _ _ ha]
      rfl
    rw [hsame]
    have hM := qsq_nonneg M
    have hle : M*M*8+((1797:Rat)*(3*M*M*8)+((1797:Rat)*(M*M))*8)≤60000*M*M := by grind
    exact ⟨hval.1.mono hle,hval.2.mono hle⟩
  obtain ⟨hf,hg,ha,hb,_,_⟩ := isRow_geometry P N e hP f g r hr
  have hv := vector_sub (value g hg r.2.1 hb) (value f hf r.1 ha)
  have h := vector_det (emitted_axis_box P N e hP f g r hr) hv
  have hm := qsq_nonneg M
  exact h.mono (by grind)

#print axioms emitted_axis_box
#print axioms emitted_row_box
end ConvexUnfolding.SectionK.ReliefPackets
