module

public import ConvexUnfolding.Nets.Canonical.WCarriedContact
public import ConvexUnfolding.Nets.Canonical.WContactRecords
public import ConvexUnfolding.Nets.Canonical.WExplicitPairs

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The two certified finite components of the canonical view

The A table covers the entire A view. The B table covers its 49 template
faces. Its additional terminal source triangle is addressed separately.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.IdentCheck ConvexUnfolding.SectionI.PropW.IdentCore
open ConvexUnfolding.SectionI.PropW.BindData ConvexUnfolding.SectionC.DyadicBounds

noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure WContactTables {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o) where
  reps : Nat → Nat → Nat
  core : Nat → CoreE
  code : Nat → Nat
  rows : Nat → Nat
  pairs : Nat
  count : Nat
  virtuals : Nat
  size : d.n≤2048
  classes : d.steps.all (wClassStep reps)=true
  coords : ∀ g, g<d.n → wCoordinateCheck d.fc g=true
  sweep : ∀ a b, a<d.n → b<d.n → a≠b → WExplicitPair d.fc core pairs a b ∨ WExplicitPair d.fc core pairs b a
  profile : ∀ i, i<pairs → wCoreProfile d.fc reps rows count virtuals vRec (core i) (code i)=true
  row : ∀ r, r<count → rowMargin (srcT x)/2<rowC d.fc (fieldAt d.fc d.steps (wSelectedHeight x o)) (rows r)
  virtual : ∀ r, r<virtuals → d.fc=fcA ∧ vRec r∈vrListA ∧
    rowMargin (srcT x)/2<vrC (fieldAt d.fc d.steps (wSelectedHeight x o)) (vRec r)

theorem w_contact_swap {x : W} {o : SectionD.BinarySourceAssembly.Output} (d : WSelectedLayout x o)
    (X L : Nat → Triangle Rat) (a b : Nat) (h : wContactBoth d X L a b) : wContactBoth d X L b a := h.symm

theorem w_finite_views (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : SectionD.BinarySourceAssembly.Output) (d : WSelectedLayout x o) (t : WContactTables d)
    (X L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat) (hX : Unfolding (canonicalInput x d.part) X)
    (hL : SectionJ.Fib.RefTreeGeometry (canonicalInput x d.part) (viewPoint x (canonicalA x d.part) (canonicalG x) o) L)
    (hU : FirstOrderField (canonicalInput x d.part).length (DeterministicTreeChecker.parent (canonicalInput x d.part))
      (DeterministicTreeChecker.left (canonicalInput x d.part)) (DeterministicTreeChecker.right (canonicalInput x d.part))
      L (viewHeight x (canonicalA x d.part) (canonicalG x) o) U)
    (C Γ : Rat) (hc : CorTF (canonicalInput x d.part).length X L U (AdmW 4) C Γ)
    (hC : C<1/power 3500) (hΓ : Γ<wVScale*(rowMargin (srcT x)/2))
    (a b : Nat) (ha : a<d.n) (hb : b<d.n) (hne : a≠b) : wContactBoth d X L a b := by
  let Y := wPhysicalDevelopment d L X
  let V := wPhysicalField d L U
  let P := wPhysicalTriangle d.fc
  have hT := w_selected_cort x src hx o d X L U hL hU C Γ hc
  have hN : 1≤srcT x := by rw [Interface.srcT_of_parse hx]; exact ReliefSelection.sourceT_pos src hx
  have hgap := w_edge_thresholds C Γ _ hN hC hΓ
  have hsize := t.size
  have core (a b k : Nat) (ha : a<d.n) (hb : b<d.n) (hk : k<t.pairs)
      (e0 : min (t.core k).1 (t.core k).2.1=a) (e1 : max (t.core k).1 (t.core k).2.1=b) : wContactBoth d X L a b := by
    have hprof := t.profile k hk
    unfold wCoreProfile at hprof
    rw [e0,e1] at hprof
    by_cases ht : t.code k%16<12
    · simp only [ht,ite_true] at hprof
      exact w_profile_contact x src hx o d X L U hX hL hU C Γ hc hgap.1 hgap.2
        t.reps t.classes t.rows t.count t.row a b (t.code k) ha hb (by omega) (by omega) ht hprof
    · simp only [ht,ite_false,Bool.and_eq_true,decide_eq_true_eq] at hprof
      let i := t.code k%16-12
      let v := vRec i
      obtain ⟨hfc,hv,hmargin⟩ := t.virtual i hprof.1
      have hvir : wVirtualProfile d.fc v a b=true := hprof.2
      have hid : v.1=a ∧ v.2.1=b ∧ v.2.2.1<3 ∧ v.2.2.2.1<3 :=
        of_decide_eq_true ((Bool.and_eq_true_iff.mp hvir).1)
      obtain ⟨ag,bg,hi,hj⟩ := hid
      clear e0 e1
      subst a
      subst b
      have hcell := w_virtual_common_point d.fc v v.1 v.2.1 hvir hi hj
      have he : cpt d.fc v.1 v.2.2.1=cpt d.fc v.2.1 v.2.2.2.1 := congrArg toQ hcell
      have hg := w_profile_physical_virtual x src hx o d L U hL hU v ha hb hi hj he hmargin
      have hg' := Rat.mul_lt_mul_of_pos_left hg (by decide +kernel : 0<wVScale)
      have hγ : Γ<wVScale*vrC (wSelectedField d L U) v := by grind
      have hT' : CorTF d.n Y (wPhysicalTriangle fcA) V (AdmW 4) C Γ := by simpa only [← hfc] using hT
      exact w_virtual_contact d.n Y V (wSelectedField d L U) C Γ hT' hC (w_physical_field x o d L U)
        _ _ v hv ha hb (by simpa only [← hfc] using hvir) hγ
  have one (a b : Nat) (ha : a<d.n) (hb : b<d.n) (h : WExplicitPair d.fc t.core t.pairs a b) : wContactBoth d X L a b := by
    rcases h with h|h|h|⟨tag,ht,h⟩|⟨k,hk,⟨h0,h1⟩|⟨h0,h1⟩⟩
    · exact w_coordinate_contact d.fc d.n Y V C Γ hT hC _ _ a b ha hb (t.coords a ha) (0,-1) true true rfl h
    · exact w_coordinate_contact d.fc d.n Y V C Γ hT hC _ _ a b ha hb (t.coords a ha) (1,0) false false rfl h
    · exact w_coordinate_contact d.fc d.n Y V C Γ hT hC _ _ a b ha hb (t.coords a ha) (-1,0) false true rfl h
    · apply w_strict_both _ _ _ _ (wEdgeVector (wNatPosition Y) a b tag)
      intro i j
      rw [w_axis_side Y a b tag i j]
      exact w_edge_certified x src hx o d X L U hL hU C Γ hc hgap.1 hgap.2 a b i.val j.val tag
        ha hb (by omega) (by omega) i.isLt j.isLt ht (Or.inl (h i.val i.isLt j.val j.isLt))
    · by_cases h : a≤b
      · exact core a b k ha hb hk (by rw [h0,h1,Nat.min_eq_left h]) (by rw [h0,h1,Nat.max_eq_right h])
      · have h' : b≤a := by omega
        exact w_contact_swap d X L b a (core b a k hb ha hk (by rw [h0,h1,Nat.min_eq_right h']) (by rw [h0,h1,Nat.max_eq_left h']))
    · by_cases h : b≤a
      · exact w_contact_swap d X L b a (core b a k hb ha hk (by rw [h0,h1,Nat.min_eq_left h]) (by rw [h0,h1,Nat.max_eq_right h]))
      · have h' : a≤b := by omega
        exact core a b k ha hb hk (by rw [h0,h1,Nat.min_eq_right h']) (by rw [h0,h1,Nat.max_eq_left h'])
  rcases t.sweep a b ha hb hne with h|h
  · exact one a b ha hb h
  · exact w_contact_swap d X L b a (one b a hb ha h)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_finite_views
