module

public import ConvexUnfolding.Nets.TheoremT.ExteriorReach
public import ConvexUnfolding.Nets.Tables.FieldCanonical
public import ConvexUnfolding.Nets.Tables.NominalHinge
public import ConvexUnfolding.Nets.TheoremT.ExteriorLowerAssembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# X1 on arbitrary decoded exterior words

Every structural conjunct of X1 is forced by the decoded three-tree forest
and the actual footprint. Rejection is therefore witnessed by one rejected
cross-component pair. Its two faces, flat triangles and nominal row evaluator
are the ones used by the exterior test itself.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorX1

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.CanB ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.Registered

noncomputable section

theorem decoded_parts (N : Nat) (hN : 0<N) (e : W) (hd : decode N e=true) :
    let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
    parts.length=3 ∧ ∀ i j, i<3 → j<3 → i≠j →
      partIdx parts (bridgeFace i)≠partIdx parts (bridgeFace j) := by
  let es := selEdges N e allV
  have hvalid := X1H.sel_bounds N e allV (fun q h => by simpa only [allV,decide_eq_true_eq] using h)
  have hbounds : ∀ p, p∈es → p.1<1797 ∧ p.2<1797 := fun p hp => ⟨(hvalid p hp).1,(hvalid p hp).2.1⟩
  have ht : treeParts 1797 allV es=some 3 := by
    unfold decode at hd
    simp only [Bool.and_eq_true,beq_iff_eq] at hd
    exact hd.1.2
  rw [treeParts_eq_uf 1797 allV es hvalid] at ht
  change ((ufRun (List.range 1797) es).map (ufGroups allList)).map List.length=some 3 at ht
  cases hr : ufRun (List.range 1797) es with
  | none => rw [hr] at ht; cases ht
  | some rep =>
    simp only [hr,Option.map_some,Option.some.injEq] at ht
    change let parts := ((ufRun (List.range 1797) es).map (ufGroups allList)).getD []
           parts.length=3 ∧ ∀ i j, i<3 → j<3 → i≠j →
             partIdx parts (bridgeFace i)≠partIdx parts (bridgeFace j)
    simp only [hr,Option.map_some,Option.getD_some]
    refine ⟨ht,?_⟩
    intro i j hi hj hne he
    have hlt (c : Nat) (hc : c<3) : bridgeFace c<1797 := Nat.lt_trans (port_faces_upper c hc) (by decide)
    have hmem (c : Nat) (hc : c<3) : bridgeFace c∈allList := by
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (hlt c hc),decide_eq_true (hlt c hc)⟩
    have heq := (partIdx_eq_iff allList rep (bridgeFace i) (bridgeFace j) (hmem i hi) (hmem j hj)).mp he
    have hreach := ((uf_some_inv 1797 es hbounds rep hr).2 _ _ (hlt i hi) (hlt j hj)).mp heq
    obtain ⟨_,_,_,cl,hcl,hport,_⟩ := decode_sound N hN e hd
    let C := fun u => cl (u+(2*N+1))
    have hpair : ∀ p, p∈es → C p.1=C p.2 := by
      intro p hp
      obtain ⟨z,hz,hb,hnp,hpi,rfl,_,_⟩ := sel_nonport N e allV p hp
      have hc := hcl z hz hb (isPortIdx_false N hpi)
      rw [extEnds_nonport N z hz hnp] at hc
      exact hc
    have hclass : ∀ u v, Reach (Adj es) u v → C u=C v := by
      intro u v h
      induction h with
      | refl => rfl
      | step h hh ih =>
        apply ih.trans
        rcases hh with h|h
        · exact hpair _ h
        · exact (hpair _ h).symm
    have hci := hport i hi
    have hcj := hport j hj
    rw [portOuter_eq N hN i hi] at hci
    rw [portOuter_eq N hN j hj] at hcj
    exact hne (hci.symm.trans ((hclass _ _ hreach).trans hcj))

theorem decoded_pair_test (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true) :
    x1Of P H nu O N e=(List.range 1797).all (fun f => inBOf N e f ||
      (List.range 1797).all (fun g => !inBOf N e g ||
        acceptFirstOrder (classifyPair (layoutTri P N e f) (layoutTri P N e g)) (rowValue P H nu O N e f g))) := by
  let parts := (ufTreeParts 1797 allList (selEdges N e allV)).getD []
  obtain ⟨hlen,hne⟩ := decoded_parts N hN e hd
  have hs : ∀ q, q<1797 → (fieldOf P H nu O N e q).isSome=true := by
    intro q hq
    unfold fieldOf
    apply fieldWith_isSome
    exact decoded_selector_coverage P H N hN e hd q hq
  have h01 : (partIdx parts (bridgeFace 0)!=partIdx parts (bridgeFace 1))=true :=
    bne_iff_ne.mpr (hne 0 1 (by decide) (by decide) (by decide))
  have h02 : (partIdx parts (bridgeFace 0)!=partIdx parts (bridgeFace 2))=true :=
    bne_iff_ne.mpr (hne 0 2 (by decide) (by decide) (by decide))
  have h12 : (partIdx parts (bridgeFace 1)!=partIdx parts (bridgeFace 2))=true :=
    bne_iff_ne.mpr (hne 1 2 (by decide) (by decide) (by decide))
  have hl : (parts.length==3)=true := beq_iff_eq.mpr hlen
  have hdet : (List.range 1797).all (fun q => decide
      (0<det2 (sub2 ((layoutTri P N e q).getD 1 (0,0)) ((layoutTri P N e q).getD 0 (0,0)))
        (sub2 ((layoutTri P N e q).getD 2 (0,0)) ((layoutTri P N e q).getD 0 (0,0)))) )=true :=
    List.all_eq_true.mpr (fun q hq => decide_eq_true (layout_det_pos P N e hP hd q (List.mem_range.mp hq)))
  have hfield := List.all_eq_true.mpr (fun q hq => hs q (List.mem_range.mp hq))
  have hhinge := nominal_hinge_of_coverage P H nu O N e hP hd hs
  rw [x1Of_eq_core]
  unfold x1Core
  dsimp only
  rw [bridge_getD 0 (by decide),bridge_getD 1 (by decide),bridge_getD 2 (by decide)]
  have tri_eq : triOf P N e=layoutTri P N e := rfl
  rw [tri_eq]
  simp only [parts] at hl h01 h02 h12
  rw [hl,h01,h02,h12,hdet,hfield,hhinge]
  simp only [Bool.true_and]
  rw [valueOf_eq_nominal]
  simp only [inBOf,bridge_getD 0 (by decide)]
  rfl


theorem rejected_pair (P : Nat → Q2) (H : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (hr : x1Of P H nu O N e=false) :
    ∃ f, f<1797 ∧ inBOf N e f=false ∧ ∃ g, g<1797 ∧ inBOf N e g=true ∧
      acceptFirstOrder (classifyPair (layoutTri P N e f) (layoutTri P N e g))
        (rowValue P H nu O N e f g)=false := by
  rw [decoded_pair_test P H nu O N hN e hP hd] at hr
  obtain ⟨f,hf,he⟩ := List.all_eq_false.mp hr
  obtain ⟨ha,hh⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_of_ne_true he)
  obtain ⟨g,hg,hh⟩ := List.all_eq_false.mp hh
  obtain ⟨hb,hc⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_of_ne_true hh)
  exact ⟨f,List.mem_range.mp hf,ha,g,List.mem_range.mp hg,by simpa only [Bool.not_eq_false'] using hb,hc⟩

#print axioms decoded_pair_test
#print axioms rejected_pair
end
end ConvexUnfolding.SectionK.ExteriorX1
