module

public import ConvexUnfolding.Nets.Tables.CoverProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Syntactic coverage of source-fan instructions

Coverage is a statement about literal expression subterms. A successful run is
the only execution premise; no numerical annotation bound or geometric
correctness field is introduced.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Reg
open ConvexUnfolding.SectionC.DividedDifference (Expr)
open ConvexUnfolding.SectionC.ExprSafety (E3)
open ConvexUnfolding.SectionC.LiteralStellarBirth (EFacet)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient reflectX)
open ConvexUnfolding.SectionC.SourcePlaneLiteral (normal sourcePoint)
open ConvexUnfolding.SectionC.SourceRootedFan (rootedFan rootedLeft rootedRight rootedBase)

def pointCoords (p : E3) : List Expr := [p.x,p.y,p.z]

def faceCoords (f : EFacet) : List Expr :=
  pointCoords f.p0 ++ pointCoords f.p1 ++ pointCoords f.p2 ++ pointCoords f.normal

theorem faceCoords_mem_facetExprs {f : EFacet} {e : Expr} (h : e∈faceCoords f) :
    e∈Con.facetExprs f := by
  simp only [faceCoords,pointCoords,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  simp only [Con.facetExprs,List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem normal_mem_faceCoords (f : EFacet) {e : Expr} (h : e∈pointCoords f.normal) :
    e∈faceCoords f := by simp [faceCoords,h]

theorem p2_mem_faceCoords (f : EFacet) {e : Expr} (h : e∈pointCoords f.p2) :
    e∈faceCoords f := by simp [faceCoords,h]

def FacetSubterm (fs : List EFacet) (e : Expr) : Prop :=
  ∃ f, f∈fs ∧ ∃ q, q∈faceCoords f ∧ ESub e q

theorem facetSubterm_mono {fs gs : List EFacet} (h : ∀ f, f∈fs → f∈gs)
    {e : Expr} (he : FacetSubterm fs e) : FacetSubterm gs e := by
  obtain ⟨f,hf,q,hq,hs⟩ := he
  exact ⟨f,h f hf,q,hq,hs⟩

theorem facetSubterm_trans {fs : List EFacet} {e q : Expr} (he : ESub e q)
    (hq : FacetSubterm fs q) : FacetSubterm fs e := by
  obtain ⟨f,hf,r,hr,hs⟩ := hq
  exact ⟨f,hf,r,hr,esub_trans he hs⟩

/-- Every register added by a constant-prefix/template block is one of its
constants or a subterm of one substituted template. -/
theorem block_sub (qs : List Rat) (k : Nat) (hk : qs.length=k)
    (ts : List VExpr) (σ : Nat → Expr) (m : Nat) (hm : m<qs.length)
    (hσ : ∀ i, σ i=Expr.const (qs[min i m]'(by omega)))
    (nodes out : List Node)
    (hr : SectionC.CircuitProgram.run nodes (qs.map Instruction.constant++
      (compileList (fun i => nodes.length+min i m) ts (nodes.length+k)).1)=some out) :
    ∃ new, out=nodes++new ∧ ∀ n, n∈new →
      (∃ q, q∈qs ∧ n.expression=Expr.const q) ∨
        (∃ t, t∈ts ∧ ESub n.expression (t.subst σ)) := by
  let cn := qs.map fun q => (⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩ : Node)
  have hslots : ∀ i, IdxN (nodes++cn) (nodes.length+min i m) (σ i) := by
    intro i
    rw [hσ i]
    exact idx_const nodes qs (min i m) (by omega)
  have hl : (nodes++cn).length=nodes.length+k := by simp [cn,hk]
  rw [run_append,run_consts,Option.bind_some] at hr
  change SectionC.CircuitProgram.run (nodes++cn)
    (compileList (fun i => nodes.length+min i m) ts (nodes.length+k)).1=some out at hr
  rw [← hl] at hr
  obtain ⟨new,he,hnew⟩ := compileList_sub (fun i => nodes.length+min i m) σ ts (nodes++cn) out
    (fun t _ => allVars_of_forall hslots t) hr
  refine ⟨cn++new,by simpa only [List.append_assoc] using he,?_⟩
  intro n hn
  rcases List.mem_append.mp hn with hn|hn
  · change n∈qs.map (fun q => (⟨.const q,SectionC.AnalyticCircuit.Annotation.constant q⟩ : Node)) at hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
    exact Or.inl ⟨q,hq,rfl⟩
  · exact Or.inr (hnew n hn)

/-- The three constant gradient slots occur in the literal normal expression. -/
theorem normal_constant_sub (g : Gradient) (q : Rat) (hq : q∈[g.1,g.2,sqn g]) :
    ∃ e, e∈pointCoords (normal g.1 g.2) ∧ ESub (.const q) e := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · refine ⟨(normal g.1 g.2).x,by simp [pointCoords],?_⟩
    exact esub_mul_l (esub_mul_l (esub_refl _))
  · refine ⟨(normal g.1 g.2).y,by simp [pointCoords],?_⟩
    exact esub_mul_l (esub_mul_l (esub_refl _))
  · refine ⟨(normal g.1 g.2).x,by simp [pointCoords],?_⟩
    exact esub_mul_l (esub_mul_r (esub_add_r (esub_neg (esub_mul_l (esub_mul_r (esub_refl _))))))

theorem rootedFan_normal_mem (r0 r1 prev : E3) (g : Gradient) (gs : List Gradient)
    {e : Expr} (he : e∈pointCoords (normal g.1 g.2)) :
    ∃ f, f∈rootedFan r0 r1 prev g gs ∧ e∈faceCoords f := by
  cases gs with
  | nil => exact ⟨rootedBase r0 r1 prev (normal g.1 g.2),by simp [rootedFan],normal_mem_faceCoords _ he⟩
  | cons h hs =>
    exact ⟨rootedLeft r0 prev (sourcePoint g.1 g.2 h.1 h.2) (normal g.1 g.2),
      by simp [rootedFan],normal_mem_faceCoords _ he⟩

theorem rootedFan_constant_sub (r0 r1 prev : E3) (g : Gradient) (gs : List Gradient)
    (q : Rat) (hq : q∈[g.1,g.2,sqn g]) :
    FacetSubterm (rootedFan r0 r1 prev g gs) (.const q) := by
  obtain ⟨e,he,hs⟩ := normal_constant_sub g q hq
  obtain ⟨f,hf,hfe⟩ := rootedFan_normal_mem r0 r1 prev g gs he
  exact ⟨f,hf,e,hfe,hs⟩

theorem reg_template_mem (r0 r1 prev : E3) (g h : Gradient) (hs : List Gradient)
    (e : Expr) (he : e∈regT.map (fun t => t.subst (gslots g h))) :
    ∃ f, f∈rootedFan r0 r1 prev g (h::hs) ∧ e∈faceCoords f := by
  rw [regT_subst] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rootedFan_normal_mem r0 r1 prev g (h::hs) (by simp [pointCoords])
  · exact rootedFan_normal_mem r0 r1 prev g (h::hs) (by simp [pointCoords])
  · exact rootedFan_normal_mem r0 r1 prev g (h::hs) (by simp [pointCoords])
  · refine ⟨rootedRight r1 prev (sourcePoint g.1 g.2 h.1 h.2) (normal g.1 g.2),by simp [rootedFan],?_⟩
    exact normal_mem_faceCoords _ (by simp [pointCoords,rootedRight])
  · refine ⟨rootedLeft r0 prev (sourcePoint g.1 g.2 h.1 h.2) (normal g.1 g.2),by simp [rootedFan],?_⟩
    exact p2_mem_faceCoords _ (by simp [pointCoords,rootedLeft])
  · refine ⟨rootedLeft r0 prev (sourcePoint g.1 g.2 h.1 h.2) (normal g.1 g.2),by simp [rootedFan],?_⟩
    exact p2_mem_faceCoords _ (by simp [pointCoords,rootedLeft])
  · refine ⟨rootedLeft r0 prev (sourcePoint g.1 g.2 h.1 h.2) (normal g.1 g.2),by simp [rootedFan],?_⟩
    exact p2_mem_faceCoords _ (by simp [pointCoords,rootedLeft])

/-- Every source instruction is covered by a coordinate of the actual source
fan, including the separate gradient-constant prefix of each block. -/
theorem srcProg_sub (r0 r1 : E3) : ∀ (gs : List Gradient) (g : Gradient) (prev : E3)
    (nodes out : List Node),
    SectionC.CircuitProgram.run nodes (srcProg nodes.length g gs)=some out →
    ∃ new, out=nodes++new ∧ ∀ n, n∈new →
      FacetSubterm (rootedFan r0 r1 prev g gs) n.expression := by
  intro gs
  induction gs with
  | nil =>
    intro g prev nodes out hr
    rw [srcProg,finBlock_eq] at hr
    have hb := block_sub [g.1,g.2,sqn g] 3 rfl finT (fslots g) 2 (by simp)
      (fslots_eq g) nodes out hr
    obtain ⟨new,he,hn⟩ := hb
    refine ⟨new,he,?_⟩
    intro n hmem
    rcases hn n hmem with ⟨q,hq,heq⟩|⟨t,ht,hs⟩
    · rw [heq]
      exact rootedFan_constant_sub r0 r1 prev g [] q hq
    · have hm : t.subst (fslots g)∈pointCoords (normal g.1 g.2) := by
        have hm := List.mem_map_of_mem (f:=fun t : VExpr => t.subst (fslots g)) ht
        rw [finT_subst] at hm
        exact hm
      obtain ⟨f,hf,hfe⟩ := rootedFan_normal_mem r0 r1 prev g [] hm
      exact ⟨f,hf,_,hfe,hs⟩
  | cons h hs ih =>
    intro g prev nodes out hr
    rw [srcProg] at hr
    obtain ⟨mid,hr1,hr2⟩ := run_split hr
    have hbRun := hr1
    rw [regBlock_eq] at hbRun
    obtain ⟨new1,he1,hn1⟩ := block_sub [g.1,g.2,sqn g,h.1,h.2,sqn h] 6 rfl regT
      (gslots g h) 5 (by simp) (gslots_eq g h) nodes mid hbRun
    have hl : mid.length=nodes.length+Lb := by
      have hl := run_length _ _ _ hr1
      have hbLen : (regBlock nodes.length g h).length=Lb := by
        rw [regBlock,List.length_append,List.length_map]
        rfl
      rw [hbLen] at hl
      exact hl
    rw [← hl] at hr2
    obtain ⟨new2,he2,hn2⟩ := ih h (sourcePoint g.1 g.2 h.1 h.2) mid out hr2
    refine ⟨new1++new2,?_,?_⟩
    · rw [he2,he1,List.append_assoc]
    · intro n hn
      rcases List.mem_append.mp hn with hn|hn
      · rcases hn1 n hn with ⟨q,hq,heq⟩|⟨t,ht,hsub⟩
        · rw [heq]
          have hq' : q∈[g.1,g.2,sqn g] ∨ q∈[h.1,h.2,sqn h] := by
            change q∈[g.1,g.2,sqn g]++[h.1,h.2,sqn h] at hq
            exact List.mem_append.mp hq
          rcases hq' with hq|hq
          · exact rootedFan_constant_sub r0 r1 prev g (h::hs) q hq
          · exact facetSubterm_mono (fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
              (rootedFan_constant_sub r0 r1 (sourcePoint g.1 g.2 h.1 h.2) h hs q hq)
        · obtain ⟨f,hf,hfe⟩ := reg_template_mem r0 r1 prev g h hs (t.subst (gslots g h))
            (List.mem_map_of_mem ht)
          exact ⟨f,hf,_,hfe,hsub⟩
      · exact facetSubterm_mono (fun f hf => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)) (hn2 n hn)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.srcProg_sub
