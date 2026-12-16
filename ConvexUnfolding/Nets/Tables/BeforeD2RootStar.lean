module
public import ConvexUnfolding.Nets.Tables.RootFixedStrain
public import ConvexUnfolding.Nets.TheoremT.TableGeometry
public import ConvexUnfolding.Nets.Unfoldings.SourceCutEdges
public import ConvexUnfolding.Nets.Labels.RecordHinges
public import ConvexUnfolding.Nets.Tables.BeforeD2RootCuts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Gluing, cyclic ordering and edge compatibility on a root descendant star
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry

open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.RootHelpers
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

noncomputable section

theorem upper_label_corners (N f : Nat) (hf : f<1797) (k : Fin 3) :
    Labels.labelAt ((extFaces N).getD f (0,0,0)) k = upperLabel N f k := by
  rw [Ext.extFaces_getD N f hf]
  rcases CP.fin3 k with rfl|rfl|rfl <;> rfl

theorem root_shape_bounds (N c : Nat) (hc : c=0 ∨ c=1 ∨ c=2) (z : Nat)
    (h : z=c ∨ MC.Src N z ∨ z=L43.baseOf c ∨ G4.isHelper (G4.guardOf c) z = true) :
    z=c ∨ (285≤z ∧ z<285+N) ∨ (10≤z ∧ z<217) := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h0,h1,h2⟩ := L43.base_vals
    right; right
    rcases hc with rfl|rfl|rfl <;> omega
  · obtain ⟨h0,h1,h2⟩ := MD.starts
    unfold G4.isHelper at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    right; right
    rcases hc with rfl|rfl|rfl <;> omega

theorem root_star_glue (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hc : check (Labels.mesh x) mask=true) (U : Nat → Fin 3 → Point Rat)
    (hU : FieldGlued (Labels.recordInput x mask).length
      (DeterministicTreeChecker.parent (Labels.recordInput x mask))
      (DeterministicTreeChecker.left (Labels.recordInput x mask))
      (DeterministicTreeChecker.right (Labels.recordInput x mask)) U)
    (S : List Nat) (hdom : ∀ z ∈ S, ST.Dom (srcN x) z) :
    let lf := fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b)
    let u := treeVertexField x mask U
    ∀ z ∈ S, ∀ w ∈ ST.nbAll (srcN x) z, ¬MC.Kmask (srcN x) mask z w →
      u (lf z w) z = u (lf w z) z ∧ u (lf z w) w = u (lf w z) w := by
  intro lf u z hz w hw hK
  have hr := (RT.valid_of_check _ _ hc).2
  have h := Labels.body_star_glue x src hx mask hc U hU S hdom z hz w hw hK
  have hp := Labels.star_pair_all (srcN x) z (Val.srcN_pos x src hx) (hdom z hz) w hw
  have he (f : Nat) (hf : f<Ext.nFaces (srcN x)) (v : Nat) :
      CT.uOf (RT.labT (Labels.labelOfData (Labels.data x)) (Labels.mesh x) mask) U
        (Labels.faceInTree x mask f) v=u (Labels.faceInTree x mask f) v := by
    have hlt := full_face_tree_lt x src hx mask hr f hf
    unfold u treeVertexField CT.uOf
    rw [Labels.labT_eq_recordLabel x src hx mask hr _ hlt 0,
      Labels.labT_eq_recordLabel x src hx mask hr _ hlt 1]
  simpa only [he _ hp.1,he _ hp.2.1] using h

theorem edge_compat_reverse (P : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (lf : Nat → Nat → Nat) (z w : Nat) (h : EdgeCompat P u lf z w) : EdgeCompat P u lf w z := by
  obtain ⟨h0,h1⟩ := h
  unfold EdgeCompat
  have he : sq (sub (P z) (P w))=sq (sub (P w) (P z)) := by unfold sq sub dot; grind
  rw [he]
  refine ⟨h0,?_⟩
  unfold dot sub at h1 ⊢
  grind

theorem corrected_fixed_compat (x mask : W) (P : Nat → Ext.Q2) (H : Nat → Rat)
    (hP : Ext.FootprintAt P (srcN x)) (U : Nat → Fin 3 → Ext.Q2)
    (hs : UpperStrain (srcN x) P H (fun f => treeVertexField x mask U (exteriorTreeFace x mask f)))
    (z : Nat) (hz0 : 10≤z) (hz1 : z<217) (w : Nat) (hw : w∈DF.nbF z) :
    EdgeCompat P (treeVertexField x mask U) (fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b)) z w := by
  let N := srcN x
  change EdgeCompat P (treeVertexField x mask U) (fun a b => Labels.faceInTree x mask (ST.lfR N a b)) z w
  have hs' : UpperStrain N P H (fun f => treeVertexField x mask U (exteriorTreeFace x mask f)) := hs
  have hwb := (DF.fixed_disk z hz0 hz1).2.2.1 w hw
  have left : ST.lfR N z w=DF.lfE z w+(2*N+1) := by
    rw [ST.lfR_eq N z w (by omega),DF.lfN,DF.lfP_fixed N _ z w (by omega) hwb (by omega)]
    omega
  have right : ST.lfR N w z=DF.lfE w z+(2*N+1) := by
    rw [ST.lfR_eq N w z (by omega),DF.lfN,DF.lfP_fixed N _ w z hwb (by omega) (by omega)]
    omega
  have side (q : Nat) (hq : q=DF.lfE z w ∨ q=DF.lfE w z) :
      sq (sub (P w) (P z)) ≠ 0 ∧ 2*dot (sub (P w) (P z))
        (sub (treeVertexField x mask U (exteriorTreeFace x mask q) w)
          (treeVertexField x mask U (exteriorTreeFace x mask q) z))=(H w-H z)*(H w-H z) := by
    obtain ⟨hq',a,b,hab,ha,hb⟩ := fixed_incident_corners N z hz0 hz1 w hw q hq
    have hn := hinge_length_nonzero _ _ _
      (hingeView_nondegenerate _ a b hab (upper_nondegenerate N P hP q hq'))
    exact ⟨by simpa only [hingeView,corner_upper,ha,hb] using hn,
      by simpa only [ha,hb] using hs' q hq' a b⟩
  have hl := side _ (Or.inl rfl)
  have hr := side _ (Or.inr rfl)
  apply compat_of_strain _ _ _ H z w hl.1
  · rw [left]
    exact hl.2
  · rw [right]
    exact hr.2

theorem root_internal_compat (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference Ext.coeffHeight x=some o)
    (ord : Nat → Order) (U : Nat → Fin 3 → Point Rat)
    (hord : ∀ f, f≤2*srcN x → ∀ j : Fin 3,
      Labels.recordLabel x mask (Labels.faceInTree x mask f) ((ord f).index j)=SourceFlat.label (srcN x) f j)
    (hs : FieldStrain (2*srcN x+1) (SourceFlat.face (srcN x) (Ext.refP o))
      (fun f j => Ext.refH o (SourceFlat.label (srcN x) f j)) 0 (sourceCornerField x mask ord U))
    (he : UpperStrain (srcN x) (Ext.refP o) (Ext.refH o)
      (fun f => treeVertexField x mask U (exteriorTreeFace x mask f)))
    (S : List Nat) (c : Nat) (hc : c<3)
    (hdom : ∀ z ∈ S, z=c ∨ (285≤z ∧ z<285+srcN x) ∨ (10≤z ∧ z<217)) :
    let lf := fun a b => Labels.faceInTree x mask (ST.lfR (srcN x) a b)
    ∀ z ∈ S, ∀ w ∈ ST.nbAll (srcN x) z, w∈S → EdgeCompat (Ext.refP o) (treeVertexField x mask U) lf z w := by
  intro lf z hz w hw wm
  let N := srcN x
  have dom (v : Nat) (hv : v∈S) : ST.Dom N v := by
    rcases hdom v hv with rfl | h | h
    · exact Or.inl hc
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have wback := ST.disk_sym N z w (Val.srcN_pos x src hx) (dom z hz) (dom w wm) hw
  have interior (v : Nat) (hv : (285≤v ∧ v<285+N) ∨ (10≤v ∧ v<217)) (t : Nat)
      (ht : t ∈ ST.nbAll N v) : EdgeCompat (Ext.refP o) (treeVertexField x mask U) lf v t := by
    rcases hv with h | h
    · obtain ⟨i,rfl⟩ : ∃ i, v=285+i := ⟨v-285,by omega⟩
      have hnb : t∈DS.nbS N (285+i) := by
        simpa only [ST.nbAll,ite_eq_right (show ¬285+i<3 by omega),
          ite_eq_left (show 285≤285+i by omega)] using ht
      have hh := SourceCut.star_tree_compat x src hx mask hr o href ord U hord hs
        (fun a b => 2*N+1+DF.lfE a b) i (by omega) t hnb
      change EdgeCompat _ _ (fun a b => Labels.faceInTree x mask (ST.lfR N a b)) (285+i) t
      unfold EdgeCompat
      simp only [ST.lfR_src N (285+i) t (Or.inl (by omega)),ST.lfR_src N t (285+i) (Or.inr (by omega))]
      exact hh
    · have hnb : t∈DF.nbF v := by
        simpa only [ST.nbAll,ite_eq_right (show ¬v<3 by omega),
          ite_eq_right (show ¬285≤v by omega)] using ht
      exact corrected_fixed_compat x mask _ _ (actual_footprint Ext.coeffHeight x src hx o href) U he v h.1 h.2 t hnb
  rcases hdom z hz with zz | h
  · rcases hdom w wm with ww | h
    · have nec := (Labels.star_pair_all N z (Val.srcN_pos x src hx) (dom z hz) w hw).distinct
      exact False.elim (nec (zz.trans ww.symm))
    · exact edge_compat_reverse _ _ _ w z (interior w h z wback)
  · exact interior z h w hw

end
end ConvexUnfolding.SectionK.RootCutGeometry

#print axioms ConvexUnfolding.SectionK.RootCutGeometry.root_star_glue
#print axioms ConvexUnfolding.SectionK.RootCutGeometry.root_internal_compat
