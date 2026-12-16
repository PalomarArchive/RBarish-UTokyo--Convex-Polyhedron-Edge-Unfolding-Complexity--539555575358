module

public import ConvexUnfolding.Nets.Canonical.WRecordValues

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The missing terminal triangle is the literal retained port of B
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatBind
open ConvexUnfolding.SectionG.SourcePatchLabels

noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def wTerminalRecord (x : W) := fullViewRecord x (wPartB x) (2*srcN x)

private theorem w_term_mem (x : W) : 2*srcN x∈wPartB x :=
  List.mem_map.mpr ⟨2,by decide +kernel,rfl⟩

private theorem w_port_pair : (2,locB 24)∈Ext.localPairs CanB.e0 := by
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨0,List.mem_filter.mpr ⟨List.mem_range.mpr (by decide),by decide +kernel⟩,by decide +kernel⟩

theorem w_terminal_traversal (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    wTraversalHinge (canonicalInput x (wPartB x)) (wRecord x (wPartB x) locB 24) (wTerminalRecord x) := by
  have hp : wPartB x∈parts x := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hm : Ext.phiN (srcN x) (locB 24)∈wPartB x := List.mem_map.mpr ⟨_,(bindB 24 (by decide)).2.2.1,rfl⟩
  apply w_retained_traversal x src hx (wPartB x) hp _ _ hm (w_term_mem x)
  apply Or.inr
  rw [Ext.retainedPairs_local _ (LocalComb.srcN_pos x src hx)]
  exact List.mem_map.mpr ⟨_,w_port_pair,rfl⟩

theorem w_terminal_face (N : Nat) (hn : 0<N) : CanB.FF N (2*N)=(0,1,284+N) := by
  rw [CanB.FF_src _ _ (Nat.le_refl _)]
  simp only [gen,ite_true,if_neg (Nat.ne_of_gt hn)]
  exact congrArg (fun k : Nat => ((0,1,k) : Nat × Nat × Nat)) (by omega)

theorem w_terminal_order_exists (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :
    ∃ T : Order, ∀ k, viewLabel x (canonicalA x (wPartB x)) (canonicalG x) (wTerminalRecord x) k=
      Labels.labelAt (0,1,284+srcN x) (T.index k) := by
  have hn := LocalComb.srcN_pos x src hx
  have hp : wPartB x∈parts x := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  obtain ⟨T,hT⟩ := full_view_record_order x src hx (wPartB x) hp _ (w_term_mem x)
  have he := w_terminal_face (srcN x) hn
  exact ⟨T,fun k => (hT k).trans (congrArg (fun tri => Labels.labelAt tri (T.index k)) he)⟩

def wTerminalOrder (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) :=
  Classical.choose (w_terminal_order_exists x src hx)

theorem w_port_label_pair (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (i j : Fin 3) :
    let lab := viewLabel x (canonicalA x (wPartB x)) (canonicalG x)
    lab (wRecord x (wPartB x) locB 24) ((wOrderB x src hx 24).inverse.index i)=
      lab (wTerminalRecord x) ((wTerminalOrder x src hx).inverse.index j) ↔
        (i=0 ∧ j=0) ∨ (i=2 ∧ j=1) := by
  intro lab
  have hr := w_order_B x src hx 24 (by decide)
  have ht := Classical.choose_spec (w_terminal_order_exists x src hx)
  change ∀ k, viewLabel x (canonicalA x (wPartB x)) (canonicalG x) (wTerminalRecord x) k=
    Labels.labelAt (0,1,284+srcN x) ((wTerminalOrder x src hx).index k) at ht
  dsimp only [lab]
  rw [hr,ht,inverse_index,inverse_index]
  have hroot (k : Fin 3) : wOriginalLabel x (cid fcB 24 k.val)=Labels.labelAt (0,4,1) k := by
    rcases MaskPermutation.fin3_cases k with rfl|rfl|rfl <;> rfl
  rw [hroot]
  rcases MaskPermutation.fin3_cases i with rfl|rfl|rfl <;> rcases MaskPermutation.fin3_cases j with rfl|rfl|rfl <;>
    simp [Labels.labelAt] <;> omega

theorem w_port_values {α : Type} (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (Q : Nat → Fin 3 → α) (hQ : wRespectsHinges (canonicalInput x (wPartB x)) Q) :
    let R := wOrderB x src hx 24
    let T := wTerminalOrder x src hx
    let r := wRecord x (wPartB x) locB 24
    let t := wTerminalRecord x
    Q r (R.inverse.index 0)=Q t (T.inverse.index 0) ∧ Q r (R.inverse.index 2)=Q t (T.inverse.index 1) := by
  intro R T r t
  let part := wPartB x
  have hp : part∈parts x := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  let lab := viewLabel x (canonicalA x part) (canonicalG x)
  have hv := canonical_view_valid x src hx part hp
  exact w_two_named_values _ _ _ _ 0 2 0 1
    (w_two_hinge_values _ (canonical_input_valid x src hx part hp) lab Q
      (view_labels_glued x src hx _ _ (canonical_A_inside x src hx part hp) hv.1 hv.2) hQ r t R T (w_terminal_traversal x src hx))
    (w_port_label_pair x src hx)

theorem w_port_opposite (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (X : Nat → Triangle Rat) (hX : Unfolding (canonicalInput x (wPartB x)) X) :
    let r := wRecord x (wPartB x) locB 24
    let t := wTerminalRecord x
    let A := permute (wOrderB x src hx 24).inverse (X r)
    let B := permute (wTerminalOrder x src hx).inverse (X t)
    Opposite (corner A 0) (corner A 2) (corner A 1) (corner B 2) := by
  intro r t A B
  let part := wPartB x
  let I := canonicalInput x part
  let lab := viewLabel x (canonicalA x part) (canonicalG x)
  let Z := fun (_ : Nat) (_ : Fin 3) => ((0,0) : Point Rat)
  let H := fun (_ : Nat) (_ : Fin 3) => (0 : Rat)
  have hp : part∈parts x := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hv := canonical_view_valid x src hx part hp
  have hF : FirstOrderField I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) X H Z := by
    refine ⟨fun _ _ _ => ⟨rfl,rfl⟩,?_⟩
    intro g hg i j
    simp [Z,H,dot,sub] <;> grind
  have hL : SectionJ.Fib.RefTreeGeometry I (fun g => corner (X g)) X := ⟨hX.1,fun _ _ _ _ => rfl,hX.2.2⟩
  have he := w_common_reorder (lab r) (lab t) (corner (X r)) (corner (X t)) (Z r) (Z t) (wOrderB x src hx 24) (wTerminalOrder x src hx)
    (w_record_hinge_field I (canonical_input_valid x src hx part hp) _ X Z H lab r t (w_terminal_traversal x src hx) hL hF
      (view_labels_glued x src hx _ _ (canonical_A_inside x src hx part hp) hv.1 hv.2))
  have hs := w_named_common_edge _ _ _ _ _ _ 0 2 0 1 he (w_port_label_pair x src hx)
  simp only [A,B,corner_permute]
  exact hs.2.2.2.2.2.2.2.2

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_terminal_traversal
#print axioms ConvexUnfolding.SectionJ.Canonical.w_port_opposite
