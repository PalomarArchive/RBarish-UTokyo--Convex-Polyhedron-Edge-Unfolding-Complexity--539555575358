module
public import ConvexUnfolding.Development.ConnectedDevelopment

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Simple paths and bounded signed counts of sparse hinge increments

Two disjoint decoded components use disjoint hinge sets. For each
increment, the net forward-minus-backward traversal count is bounded by
the number of edges carrying that increment, independently of path length.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefWalk
open ConvexUnfolding.ConnectedDevelopment

abbrev Edge := Nat × Nat
def visited (r : Nat) (es : List Edge) := r::es.map Prod.snd

inductive Trail (R : Nat → Nat → Prop) (r : Nat) : Nat → List Edge → Prop
  | start : Trail R r r []
  | step {a b es} : Trail R r a es → R a b → b∉visited r es →
      Trail R r b ((a,b)::es)

theorem Trail.prefix {R r q es} (h : Trail R r q es) (v : Nat) (hv : v∈visited r es) :
    ∃ es', Trail R r v es' := by
  induction h with
  | start =>
    have := List.mem_singleton.mp hv
    subst v
    exact ⟨[],.start⟩
  | @step a b t htab hadj hf ih =>
    change v∈r::b::t.map Prod.snd at hv
    rcases List.mem_cons.mp hv with hr|hh
    · subst v; exact ⟨[],.start⟩
    · rcases List.mem_cons.mp hh with hb|ht
      · subst v; exact ⟨_,.step htab hadj hf⟩
      · exact ih (List.mem_cons_of_mem r ht)

theorem trail_of_reach {R r q} (h : Reach R r q) : ∃ es, Trail R r q es := by
  induction h with
  | refl => exact ⟨[],.start⟩
  | @step a b _ hab ih =>
    obtain ⟨es,ht⟩ := ih
    by_cases hb : b∈visited r es
    · exact ht.prefix b hb
    · exact ⟨_,.step ht hab hb⟩

theorem Trail.target_mem {R r q es} (h : Trail R r q es) : q∈visited r es := by
  cases h with
  | start => exact List.mem_cons_self
  | step => exact List.mem_cons_of_mem _ List.mem_cons_self

theorem Trail.edge_ends {R r q es} (h : Trail R r q es) (e : Edge) (he : e∈es) :
    R e.1 e.2 ∧ e.1∈visited r es ∧ e.2∈visited r es := by
  induction h with
  | start => cases he
  | @step a b t ht hadj hf ih =>
    have inc {x : Nat} (hx : x∈visited r t) : x∈visited r ((a,b)::t) := by
      rcases List.mem_cons.mp hx with hx|hx
      · exact List.mem_cons.mpr (Or.inl hx)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨hadj,inc ht.target_mem,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨hr,ha,hb⟩ := ih he
      exact ⟨hr,inc ha,inc hb⟩

theorem Trail.nodup {R r q es} (h : Trail R r q es) : es.Nodup := by
  induction h with
  | start => exact List.nodup_nil
  | @step a b t ht hadj hf ih =>
    exact List.nodup_cons.mpr ⟨fun hm => hf (ht.edge_ends _ hm).2.2,ih⟩

theorem Trail.same_component {R r q es} (h : Trail R r q es) (C : Nat → Bool)
    (hc : ∀ a b, R a b → C a=C b) (v : Nat) (hv : v∈visited r es) : C v=C r := by
  induction h generalizing v with
  | start =>
    have hvr := List.mem_singleton.mp hv
    exact congrArg C hvr
  | @step a b t ht hadj hf ih =>
    rcases List.mem_cons.mp hv with h0|h1
    · exact congrArg C h0
    · change v∈b::t.map Prod.snd at h1
      rcases List.mem_cons.mp h1 with h2|h3
      · exact (congrArg C h2).trans ((hc a b hadj).symm.trans (ih a ht.target_mem))
      · exact ih v (List.mem_cons_of_mem _ h3)

def flip (e : Edge) : Edge := (e.2,e.1)

theorem disjoint_trails {R a b f g xs ys} (h : Trail R a f xs) (k : Trail R b g ys)
    (C : Nat → Bool) (hc : ∀ i j, R i j → C i=C j) (hd : C f≠C g) :
    ((xs.map flip)++ys).Nodup := by
  have ha := h.same_component C hc f h.target_mem
  have hb := k.same_component C hc g k.target_mem
  apply List.nodup_append.mpr
  refine ⟨List.Pairwise.map flip (fun u v huv (he : flip u=flip v) => huv (congrArg flip he)) h.nodup,k.nodup,?_⟩
  intro e he y hy eq
  subst y
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  have h1 := h.same_component C hc x.1 (h.edge_ends x hx).2.1
  have h2 := k.same_component C hc x.1 (k.edge_ends (flip x) hy).2.2
  exact hd (ha.trans (h1.symm.trans (h2.trans hb.symm)))

def countWithin (es s : List Edge) : Nat := (es.filter (fun e => decide (e∈s))).length
def signedCount (es pos neg : List Edge) : Int := (countWithin es pos:Int)-(countWithin es neg:Int)

theorem signedCount_bound (es pos neg : List Edge) (h : es.Nodup) (n : Nat) (hp : pos.length≤n)
    (hn : neg.length≤n) : -(n:Int)≤signedCount es pos neg ∧ signedCount es pos neg≤(n:Int) := by
  have bound (s : List Edge) : countWithin es s≤s.length := by
    apply List.Nodup.length_le_of_subset (h.filter _)
    intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have h1 := bound pos
  have h2 := bound neg
  unfold signedCount
  omega

theorem Trail.telescope {R r q es} (h : Trail R r q es) (V : Nat → Rat) (dv : Edge → Rat)
    (he : ∀ a b, R a b → V b=V a+dv (a,b)) : V q=V r+(es.map dv).sum := by
  induction h with
  | start => simp only [List.map_nil,List.sum_nil,Rat.add_zero]
  | @step a b t ht hadj hf ih =>
    rw [he a b hadj,ih]
    simp only [List.map_cons,List.sum_cons]; grind

#print axioms trail_of_reach
#print axioms disjoint_trails
#print axioms signedCount_bound
end ConvexUnfolding.SectionK.ReliefWalk
