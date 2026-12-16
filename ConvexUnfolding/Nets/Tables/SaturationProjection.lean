module
public import ConvexUnfolding.Nets.Tables.SaturationFullTree

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Restricting a union-find forest across an injection of vertex labels

A retained local edge has the image of both its endpoints in the global
run at the same position. Other global edges can be omitted.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.PropW.TreeCert (ufJoin_some_ne)
open ConvexUnfolding.SectionJ.Development.UnionForest

def ImageRefines (n : Nat) (F : Nat → Nat) (a b : List Nat) : Prop :=
  ∀ u v, u<n → v<n → ufFind a u=ufFind a v → ufFind b (F u)=ufFind b (F v)

theorem project_run {α : Type} (n m : Nat) (F : Nat → Nat) (hf : ∀ u, u<n → F u<m)
    (small big : α → Option (Nat × Nat))
    (xs : List α) (a b r : List Nat) (ha : a.length=n) (hb : b.length=m)
    (hR : ImageRefines n F a b)
    (hproj : ∀ x ∈ xs, ∀ p, small x=some p →
      big x=some (F p.1,F p.2) ∧ p.1<n ∧ p.2<n)
    (hr : ufRun b (xs.filterMap big)=some r) :
    ∃ t, ufRun a (xs.filterMap small)=some t := by
  induction xs generalizing a b with
  | nil => exact ⟨a,rfl⟩
  | cons x xs ih =>
    have hp := hproj x (by simp)
    have hps := fun y (hy : y∈xs) => hproj y (by simp [hy])
    cases hs : small x with
    | none =>
      rw [List.filterMap_cons,hs] ; simp only
      cases hg : big x with
      | none => exact ih a b ha hb hR hps (by simpa [hg] using hr)
      | some g =>
        cases hj : ufJoin b g with
        | none => simp [hg,ufRun,hj] at hr
        | some br =>
          apply ih a br ha ((join_length hj).trans hb) _ hps (by simpa [hg,ufRun,hj] using hr)
          intro u v hu hv he
          apply (join_find hj (F u) (F v) (by rw [hb]; exact hf u hu) (by rw [hb]; exact hf v hv)).mpr
          exact Or.inl (hR u v hu hv he)
    | some p =>
      obtain ⟨hg,hu,hv⟩ := hp p hs
      cases hjb : ufJoin b (F p.1,F p.2) with
      | none => simp [hg,ufRun,hjb] at hr
      | some br =>
        have hbr := (join_length hjb).trans hb
        cases hja : ufJoin a p with
        | none =>
          have he : ufFind a p.1=ufFind a p.2 := by
            unfold ufJoin at hja
            split at hja
            · assumption
            · simp at hja
          exact False.elim ((ufJoin_some_ne hjb) (hR _ _ hu hv he))
        | some ar =>
          have href : ImageRefines n F ar br := by
            intro u v huv hvv he
            apply (join_find hjb (F u) (F v) (by rw [hb]; exact hf u huv) (by rw [hb]; exact hf v hvv)).mpr
            rcases (join_find hja u v (by omega) (by omega)).mp he with h|⟨h,k⟩|⟨h,k⟩
            · exact Or.inl (hR _ _ huv hvv h)
            · exact Or.inr (Or.inl ⟨hR _ _ huv hu h,hR _ _ hvv hv k⟩)
            · exact Or.inr (Or.inr ⟨hR _ _ huv hv h,hR _ _ hvv hu k⟩)
          obtain ⟨t,ht⟩ := ih ar br ((join_length hja).trans ha) hbr href hps
            (by simpa [hg,ufRun,hjb] using hr)
          exact ⟨t,by simpa [hs,ufRun,hja] using ht⟩

theorem success_suffix (xs ys : List (Nat × Nat)) (b r : List Nat)
    (hr : ufRun b (xs++ys)=some r) :
    ∃ b', b'.length=b.length ∧ ufRun b' ys=some r := by
  induction xs generalizing b with
  | nil => exact ⟨b,rfl,hr⟩
  | cons x xs ih =>
    cases hj : ufJoin b x with
    | none => simp [ufRun,hj] at hr
    | some q =>
      obtain ⟨b',hl,h⟩ := ih q (by simpa [ufRun,hj] using hr)
      exact ⟨b',hl.trans (join_length hj),h⟩

#print axioms project_run
end ConvexUnfolding.SectionK.Saturation
