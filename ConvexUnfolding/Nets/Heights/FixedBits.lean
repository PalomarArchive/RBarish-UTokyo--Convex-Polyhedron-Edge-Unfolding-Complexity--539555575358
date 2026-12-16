module

public import ConvexUnfolding.Nets.Heights.FixedDen
public import ConvexUnfolding.Nets.Heights.LinAnnotate
public import ConvexUnfolding.Nets.Heights.CoeffHeight

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# SB2, fixed vertices: binary heights of the fixed reference coordinates

Module `ConvexUnfolding.Nets.Heights.FixedBits`, namespace
`ConvexUnfolding.SectionI.SizeBounds`.

Every fixed reference corner is `(x, y, h0 + t3·g + Σ t_i b_i + (t3/2^768)·ε·d)` with `x, y, h0, g, b_i`
read off the certified table (`fixed_corner_forms`). The table numerators are bounded by one
kernel check (`vtab_sizeOK`). The perturbation component `d` depends on `ξ` only: it is the value at `ξ`
of a polynomial from the *fixed* (input-independent) replay `polyRun` of the 887 births over the carrier
`List Rat` (polynomials in `ξ`), which is related to the symbolic replay `formRun ξ` by the inherited
`rhist_map` (`formRun_d`). A finite list has a bound (`poly_bound`, an existential constant `K` that is
never evaluated), and `pev_height` bounds the value at `ξ = 2^-m` by `K·(m+1)`.

**Proved:** `fixed_corner_heights`: `∃ K, ∀ N T ≥ 1, ∀ m, ∀ actual fixed history at relief
`Con.relief N T (1/2^m)`, every reference corner has `Height 1096` footprint coordinates and height of
binary height `≤ 54·LT + 4·bitLength (N+1) + K·(m+1) + 130000`. -/

@[expose] public section
namespace ConvexUnfolding.SectionI.SizeBounds

open ConvexUnfolding.SectionC ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionC.LiteralStellarBirth ConvexUnfolding.SectionC.ExprSafety
open ConvexUnfolding.SectionC.CyclicHistory ConvexUnfolding.SectionC.HistoryPlan
open ConvexUnfolding.SectionC.FixedGuardData ConvexUnfolding.SectionC.CircuitProgram
open ConvexUnfolding.SectionH.FixedSupport ConvexUnfolding.SectionH.FixedSupport.Cert
open ConvexUnfolding.SectionI.ReliefSelection (baselineRelief baselinePrecision boxCoord baselineRelief_dyadic
  reliefEpsilon)
open ConvexUnfolding.SectionC.SourceCoefficientHeights (height_natCast height_nat_bitLength height_power_two)
open ConvexUnfolding.RationalHeight
open ConvexUnfolding.SectionB.FiniteSchedule (bitLength)

/-! ## Polynomials in `ξ` -/

/-- Horner value of a coefficient list. -/
def pev (xi : Rat) : List Rat → Rat
  | [] => 0
  | a::P => a+xi*pev xi P

def padd : List Rat → List Rat → List Rat
  | [], Q => Q
  | a::P, [] => a::P
  | a::P, b::Q => (a+b)::padd P Q

def pscale (c : Rat) (P : List Rat) : List Rat := P.map (c*·)

theorem pev_padd (xi : Rat) : ∀ P Q : List Rat, pev xi (padd P Q)=pev xi P+pev xi Q
  | [], Q => by simp only [padd,pev]; grind
  | a::P, [] => by simp only [padd,pev]; grind
  | a::P, b::Q => by
    simp only [padd,pev,pev_padd xi P Q]; grind

theorem pev_pscale (xi c : Rat) : ∀ P : List Rat, pev xi (pscale c P)=c*pev xi P
  | [] => by simp only [pscale,List.map,pev]; grind
  | a::P => by
    have h := pev_pscale xi c P
    simp only [pscale,List.map_cons,pev] at h ⊢
    rw [h]; grind

def polyAp (c0 c1 c2 : Rat) (P0 P1 P2 R : List Rat) : List Rat :=
  padd (padd (padd (pscale c0 P0) (pscale c1 P1)) (pscale c2 P2)) R

theorem pev_polyAp (xi : Rat) (c0 c1 c2 : Rat) (P0 P1 P2 R : List Rat) :
    pev xi (polyAp c0 c1 c2 P0 P1 P2 R)=ratAp c0 c1 c2 (pev xi P0) (pev xi P1) (pev xi P2) (pev xi R) := by
  simp only [polyAp,pev_padd,pev_pscale,ratAp]

def mono (n : Nat) : List Rat := List.replicate n 0++[1]

theorem pev_mono (xi : Rat) : ∀ n : Nat, pev xi (mono n)=xi^n
  | 0 => by simp only [mono,List.replicate,List.nil_append,pev]; grind
  | n+1 => by
    have h := pev_mono xi n
    simp only [mono,List.replicate_succ,List.cons_append,pev] at h ⊢
    rw [h,Rat.pow_succ]; grind

/-- The perturbation profile of birth `k` as a polynomial in `ξ`. -/
def pertPoly (k : Nat) : List Rat := if k<884 then (if k/68<2 then mono (k+1) else []) else []

theorem pev_pertPoly (xi : Rat) (k : Nat) : pev xi (pertPoly k)=pertUnit xi k := by
  unfold pertPoly pertUnit
  split
  · split
    · exact pev_mono xi (k+1)
    · rfl
  · rfl

/-- Input-independent macro data in the polynomial carrier. -/
def macroP : List (RFacet (List Rat)) := macroRef.map (RFacet.map (fun _ => []))

/-- The fixed polynomial replay of the 887 births (input-independent). -/
def polyRun : Option (List (RFacet (List Rat))) := rhist polyAp macroP (planItems pertPoly)

theorem rfacet_map_map {X Y Z : Type} (φ : Y → Z) (ψ : X → Y) (f : RFacet X) :
    (f.map ψ).map φ=f.map (fun z => φ (ψ z)) := rfl

/-- **The perturbation components of `formRun ξ` are values of the fixed polynomial replay.** -/
theorem formRun_d (xi : Rat) (outx : List (RFacet HForm)) (hx : formRun xi=some outx) :
    ∃ outP, polyRun=some outP ∧ outx.map (RFacet.map HForm.d)=outP.map (RFacet.map (pev xi)) := by
  have hd := rhist_map formAp ratAp HForm.d (fun _ _ _ _ _ _ _ => rfl) macroForm
    (planItems (unitForm xi)) outx hx
  have hs : polyRun.isSome=true := by
    unfold polyRun
    rw [rhist_isSome]
    have h2 := rhist_isSome formAp macroForm (planItems (unitForm xi))
    unfold formRun at hx
    rw [hx] at h2
    have hl : macroP.length=macroForm.length := by unfold macroP macroForm; simp
    rw [hl]
    unfold planItems
    rw [planItemsFrom_idx pertPoly (unitForm xi)]
    exact h2.symm
  obtain ⟨outP,hP⟩ := Option.isSome_iff_exists.mp hs
  have hp := rhist_map polyAp ratAp (pev xi) (fun _ _ _ _ _ _ _ => pev_polyAp xi _ _ _ _ _ _ _) macroP
    (planItems pertPoly) outP hP
  refine ⟨outP,hP,?_⟩
  have e1 : macroP.map (RFacet.map (pev xi))=macroForm.map (RFacet.map HForm.d) := by
    unfold macroP macroForm
    simp only [List.map_map]
    apply List.map_congr_left
    intro f _
    rfl
  have e2 : (planItems pertPoly).map (RItem.map (pev xi))=(planItems (unitForm xi)).map (RItem.map HForm.d) := by
    unfold planItems
    rw [planItemsFrom_map,planItemsFrom_map]
    have hf : (fun j => pev xi (pertPoly j))=(fun j => (unitForm xi j).d) := funext fun j => pev_pertPoly xi j
    rw [hf]
  rw [e1,e2,hd] at hp
  exact Option.some.inj hp

theorem pev_height (xi : Rat) (m : Nat) (hxi : Height m xi) :
    ∀ P : List Rat, Height ((P.map Con.ratBits).sum+P.length*(m+1)) (pev xi P)
  | [] => by simp only [pev]; exact height_mono height_zero (Nat.zero_le _)
  | a::P => by
    have h := height_add (height_of_ratBits a) (height_mul hxi (pev_height xi m hxi P))
    refine height_mono h ?_
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Cost of one polynomial. -/
def pcost (P : List Rat) : Nat := (P.map Con.ratBits).sum+P.length

/-- **A uniform bound for the fixed polynomial replay** (existential; never evaluated). -/
theorem poly_bound : ∃ K : Nat, ∀ outP, polyRun=some outP → ∀ F, F∈outP →
    pcost F.p0.z≤K ∧ pcost F.p1.z≤K ∧ pcost F.p2.z≤K := by
  cases h : polyRun with
  | none => exact ⟨0,fun _ h' => by cases h'⟩
  | some outP =>
    refine ⟨Con.maxList (outP.map fun F => max (pcost F.p0.z) (max (pcost F.p1.z) (pcost F.p2.z))),?_⟩
    intro outP' h' F hF
    cases Option.some.inj h'
    have := Con.le_maxList _ _ (List.mem_map_of_mem (f := fun F : RFacet (List Rat) =>
      max (pcost F.p0.z) (max (pcost F.p1.z) (pcost F.p2.z))) hF)
    omega

theorem pev_height_cost (xi : Rat) (m : Nat) (hxi : Height m xi) (P : List Rat) (K : Nat) (hK : pcost P≤K) :
    Height (K*(m+1)) (pev xi P) := by
  refine height_mono (pev_height xi m hxi P) ?_
  unfold pcost at hK
  have := Nat.mul_le_mul_right (m+1) hK
  rw [Nat.add_mul] at this
  have h2 : (P.map Con.ratBits).sum≤(P.map Con.ratBits).sum*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ## Table sizes -/

/-- Numerator sizes of one record. -/
def sizeOK (v : VRec) : Bool :=
  decide (v.x.val.natAbs≤2^548) && decide (v.y.val.natAbs≤2^548) && decide (v.h0.val.natAbs≤2^1337) &&
  decide (v.g.val.natAbs≤2^568) && decide (v.b0.val.natAbs≤2^986) && decide (v.b1.val.natAbs≤2^986) &&
  decide (v.b2.val.natAbs≤2^986)

theorem vtab_sizeOK : vtab.all sizeOK=true := by decide +kernel

theorem glob_sizes : glob.dx≤2^548 ∧ glob.dh≤2^1336 := by decide +kernel

theorem height_power (k : Nat) : Height k (power k) := height_power_two k

theorem height_inv_power (k : Nat) : Height k (1/power k) := by
  have := height_div height_one (height_power k)
  rwa [Nat.zero_add] at this

theorem height_intCast (n : Int) (B : Nat) (h : n.natAbs≤2^B) : Height B (n : Rat) := by
  unfold Height
  rw [Rat.num_intCast,Rat.den_intCast]
  exact ⟨h,Nat.one_le_two_pow⟩

theorem height_ratio (q : Rat) (n : Int) (d : Nat) (A B : Nat) (hd : (d : Rat)≠0) (h : q*(d : Rat)=(n : Rat))
    (hn : n.natAbs≤2^A) (hdB : d≤2^B) : Height (A+B) q := by
  have e : q=(n : Rat)/(d : Rat) := by rw [←h]; grind
  rw [e]
  exact height_div (height_intCast n A hn) (height_natCast d B hdB)

/-! ## Fixed corners -/

theorem dx_ne : (glob.dx : Rat)≠0 := by
  have : glob.dx≠0 := by decide +kernel
  intro h; have h' : (glob.dx : Rat)=((0 : Nat) : Rat) := h
  rw [Rat.natCast_inj] at h'; exact this h'

theorem dh_ne : (glob.dh : Rat)≠0 := by
  have : glob.dh≠0 := by decide +kernel
  intro h; have h' : (glob.dh : Rat)=((0 : Nat) : Rat) := h
  rw [Rat.natCast_inj] at h'; exact this h'

/-- Heights of one table-related corner. -/
theorem corner_heights (N T : Nat) (hT : 1≤T) (m K : Nat)
    (P : RPt HForm) (v : VRec) (hv : v∈vtab) (hrel : CornerRel glob P v) (hd : Height (K*(m+1)) P.z.d) :
    Height 1096 P.x ∧ Height 1096 P.y ∧
    Height (54*bitLength T+4*bitLength (N+1)+K*(m+1)+130000)
      (HForm.eval (1/(T : Rat)) (boxCoord 0 T) (boxCoord 1 T) (boxCoord 2 T) (reliefEpsilon N T) P.z) := by
  have hs := List.all_eq_true.mp vtab_sizeOK v hv
  simp only [sizeOK,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨sx,sy⟩,sh⟩,sg⟩,s0⟩,s1⟩,s2⟩ := hs
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,_,_⟩ := hrel
  have hx := height_ratio _ _ _ 548 548 dx_ne r1 sx glob_sizes.1
  have hy := height_ratio _ _ _ 548 548 dx_ne r2 sy glob_sizes.1
  have hh0 := height_ratio _ _ _ 1337 1336 dh_ne r3 sh glob_sizes.2
  have hg := height_ratio _ _ _ 568 1336 dh_ne r4 sg glob_sizes.2
  have hb0 := height_ratio _ _ _ 986 1336 dh_ne r5 s0 glob_sizes.2
  have hb1 := height_ratio _ _ _ 986 1336 dh_ne r6 s1 glob_sizes.2
  have hb2 := height_ratio _ _ _ 986 1336 dh_ne r7 s2 glob_sizes.2
  have ht3 : Height (bitLength T) (1/(T : Rat)) := by
    have := height_div height_one (height_nat_bitLength T)
    simpa only [Nat.zero_add] using this
  have hti : ∀ i, Height (2*baselinePrecision T+350) (boxCoord i T) := by
    intro i
    obtain ⟨s,hs',hlt⟩ := baselineRelief_dyadic i T hT
    have h1 := height_div (height_natCast s _ (Nat.le_of_lt hlt)) (height_power (baselinePrecision T))
    have h2 := height_mul h1 (height_power 350)
    unfold boxCoord; rw [hs']
    exact height_mono h2 (by omega)
  have he := Ext.reliefEpsilon_height N T
  have h768 : Height 768 (power 768) := height_power 768
  refine ⟨hx,hy,?_⟩
  unfold HForm.eval
  have hz := height_add (height_add (height_add (height_add (height_add hh0 (height_mul ht3 hg))
    (height_mul (hti 0) hb0)) (height_mul (hti 1) hb1)) (height_mul (hti 2) hb2))
    (height_mul (height_mul (height_div ht3 h768) he) hd)
  refine height_mono hz ?_
  unfold baselinePrecision
  omega

/-- **Fixed reference corners have heights linear in `LT`, `bitLength (N+1)` and `m`** (`ξ = 2^-m`). -/
theorem fixed_corner_heights : ∃ K : Nat, ∀ (N T : Nat), 1≤T → ∀ (m : Nat) (env : List Node),
    run [] MacroCircuitData.program=some env → ∀ out : List EFacet,
    history (MacroCircuitLift.facets env) (fixedActions (Con.relief N T (1/power m)))=some out →
    ∀ f, f∈out → ∀ c, (c=(refFacet f).p0 ∨ c=(refFacet f).p1 ∨ c=(refFacet f).p2) →
      Height 1096 c.x ∧ Height 1096 c.y ∧ Height (54*bitLength T+4*bitLength (N+1)+K*(m+1)+130000) c.z := by
  obtain ⟨K,hK⟩ := poly_bound
  refine ⟨K,fun N T hT m env hrun out hh f hf c hc => ?_⟩
  have hxi : Height m (1/power m) := height_inv_power m
  have hxi0 : 0≤1/power m := by
    have := power_pos m
    rw [Rat.div_def,Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr this)
  have hxi1 : 1/power m≤1 := radius_le_one m
  rw [Con.relief_box] at hh
  obtain ⟨outx,hx,hall⟩ := fixed_corner_forms env hrun _ _ _ _ _ _ hxi0 hxi1 out hh
  obtain ⟨outP,hP,hdP⟩ := formRun_d _ outx hx
  obtain ⟨F,hF,hFe,va,vb,vc,ha,hb,hcm,r0,r1,r2⟩ := hall f hf
  have hFd : F.map HForm.d∈outP.map (RFacet.map (pev (1/power m))) := by
    rw [←hdP]; exact List.mem_map_of_mem hF
  obtain ⟨Q,hQ,hQe⟩ := List.mem_map.mp hFd
  have hk := hK outP hP Q hQ
  have d0 : F.p0.z.d=pev (1/power m) Q.p0.z := congrArg (fun G : RFacet Rat => G.p0.z) hQe.symm
  have d1 : F.p1.z.d=pev (1/power m) Q.p1.z := congrArg (fun G : RFacet Rat => G.p1.z) hQe.symm
  have d2 : F.p2.z.d=pev (1/power m) Q.p2.z := congrArg (fun G : RFacet Rat => G.p2.z) hQe.symm
  rw [hFe] at hc
  rcases hc with rfl|rfl|rfl
  · exact corner_heights N T hT m K F.p0 va ha r0 (by rw [d0]; exact pev_height_cost _ m hxi _ K hk.1)
  · exact corner_heights N T hT m K F.p1 vb hb r1 (by rw [d1]; exact pev_height_cost _ m hxi _ K hk.2.1)
  · exact corner_heights N T hT m K F.p2 vc hcm r2 (by rw [d2]; exact pev_height_cost _ m hxi _ K hk.2.2)

end ConvexUnfolding.SectionI.SizeBounds
