# Convex-Polyhedron-Edge-Unfolding-Complexity: deciding and counting the nets of a rational convex polyhedron with rational area triangular faces

Author and maintainer: Robert D. Barish (rbarish@ims.u-tokyo.ac.jp).

Cut the surface of a convex polyhedron along some of its edges, so that it stays in one piece, and lay it flat. If no two faces overlap, the result is a *net* of the polyhedron. This repository contains a Lean 4 proof that nets are hard to find and hard to count:

> For convex polyhedra with rational vertex coordinates and rational area triangular faces, deciding whether a net exists is NP-complete, and counting the nets is #P-complete.

Both statements hold for nets, in which faces may touch along their boundaries, and for *strict nets*, in which faces meet only where they are still joined.

The proof also bounds the running time. Let *F* be the number of faces and *L* the length of the input in bits. Under the Satisfiability Hypothesis, no algorithm decides whether a net exists, or counts the nets, in time 2<sup>*O*(*F*<sup>*α*</sup>)</sup> for any fixed *α* < 1, or in time 2<sup>*O*(*L*<sup>*α*</sup>)</sup> for any fixed *α* < 1/3. Without any hypothesis, both can be done in time 2<sup>*O*(*L*/log *L*)</sup>.

The proof is computer-assisted, and the Lean kernel checks all of it. The conventions behind these statements (the input format, the notion of net, the way nets are counted and the kind of reduction) are fixed under [Terminology](#terminology) and [Statements](#statements).

[![The reduction as an animation of six minutes](images/05-net.jpg)](video/RBarish_UTokyo_Convex_Unfolding_Complexity.mp4)

The picture links to a silent animation of the reduction, [`video/RBarish_UTokyo_Convex_Unfolding_Complexity.mp4`](video/RBarish_UTokyo_Convex_Unfolding_Complexity.mp4) (6 min 31 s). The section [The reduction, step by step](#the-reduction-step-by-step) walks through it frame by frame.

## Terminology

**Rational convex polyhedron.** A convex polyhedron whose vertices have rational coordinates.

**Inputs.** The results are about the rational convex polyhedra all of whose faces are rational area triangles, and about no others. A polyhedron with a face of four or more sides, or with an irrational area triangular face, is not an input, and nothing is claimed about it. The tetrahedron with vertices (0,0,0), (1,0,0), (0,1,0) and (0,0,1) is an example: one of its faces has area √3/2. The condition on the areas keeps unfolding exact. When every face has rational area, the faces of an edge unfolding can be placed at rational coordinates, so rational arithmetic decides whether two of them overlap.

**Input word.** A polyhedron is given as a binary word that lists its vertices, its triangular faces and, for each face, a rational number equal to twice its area. An irrational area face has no such number, which is how the condition on the areas is enforced. A checker recomputes the convex hull of the vertices and accepts the word only if the listed triangles are exactly the faces of the hull and every area is correct. Any other word is *invalid*: it has no net, and its count is zero.

**Edge unfolding, cut tree, hinge.** An edge unfolding cuts the surface along a spanning tree of its edges, the *cut tree*, and flattens it into the plane without stretching it. The edges that are not cut are the *hinges*. They connect all faces without a cycle, so each face is placed next to a neighbor across a hinge, and the cut tree determines the result.

**Tile.** The image of a face in the plane.

**Net.** An edge unfolding in which no two tiles have a common interior point. Tiles may touch along their boundaries.

**Strict net.** A net in which two tiles meet only where their faces are joined: along a hinge, or at a vertex around which hinges still connect them. Equivalently, an edge unfolding onto a simple polygon.

**Weak and strong.** The Lean sources say *weak* for net and *strong* for strict net.

**Mask.** A word with one bit per edge that says whether the edge is a hinge. The mask is the witness that is checked, and masks are what is counted: two different masks count as two nets, even when the flat shapes are congruent.

**NP-complete, #P-complete.** A decision problem is NP-complete if a proposed witness can be checked in polynomial time and every problem with that property reduces to it in polynomial time. A counting problem is in #P if it counts the witnesses that a polynomial-time checker accepts, and it is #P-complete if, in addition, every problem in #P reduces to it.

**Many-one counting reduction (weakly parsimonious reduction).** A reduction from a counting problem *f* to a counting problem *g* that consists of two polynomial-time computable functions, a query *q* and a factor *φ* with *φ(x)* > 0, such that *g(q(x))* = *φ(x)* · *f(x)* for every input *x*. One question about *g* and one exact division give *f(x)*. In the Lean sources this is `MultiplicativePolyReduction`.

**F and L.** For an input word, *F* is the number of faces of the polyhedron and *L* is the length of the word in bits.

The terms of the construction (squeeze, cap, rim, cell, source, curvature, dart, load, baseline vertex) are defined where they first appear in the walkthrough below.

## Statements

`comparator.json` selects six theorems. Their statements, with every definition they use, are in `Challenge.lean`, which depends only on Lean core. The proofs are imported by `Solution.lean`.

| Declaration | Statement |
| --- | --- |
| `ConvexUnfolding.SectionJ.Assembly.weak_classification` | The set of input words that have a net is NP-complete. The number of nets is a #P function, and every #P function reduces to it by a many-one counting reduction. |
| `ConvexUnfolding.SectionJ.Assembly.strong_classification` | The same for strict nets. |
| `PalomarUnfolding.face_power` | Assume the hypothesis on 3-SAT stated below. Then, for nets and for strict nets, neither deciding nor counting is possible in time polynomial in *L* times 2<sup>*O*(*F*<sup>*α*</sup>)</sup>, for any fixed *α* < 1. |
| `PalomarUnfolding.bit_power` | Under the same hypothesis, neither is possible in time polynomial in *L* times 2<sup>*O*(*L*<sup>*α*</sup>)</sup>, for any fixed *α* < 1/3. |
| `PalomarUnfolding.bit_upper` | Without any hypothesis, a fixed machine decides, and a fixed machine counts, in time 2<sup>*O*(*L*/log *L*)</sup>, for nets and for strict nets. |
| `PalomarUnfolding.sat_profile` | A machine that decides either problem within a running time *T*(*F*, *L*) that is nondecreasing in both arguments gives a machine that decides 3-SAT, for a formula with *n* variables and *m* clauses, in polynomial time plus *T* evaluated at 1828 + 12*n* + 108*m* faces and at an explicit bound on the bit length, on the order of (*n* + *m*)<sup>3</sup> log<sup>2</sup>(*n* + *m*). |

The hypothesis of the two lower bounds is the premise `SATHard`: for every fixed power *α* < 1, no deterministic machine decides the satisfiability of formulas in conjunctive normal form with at most three literals per clause in time polynomial in the length of the formula times 2<sup>*O*((*n* + *m*)<sup>*α*</sup>)</sup>, where *n* is the number of variables and *m* the number of clauses. The premise appears in the signatures of the two theorems. Powers are rational, and they are stated by integer inequalities. All running times are for deterministic single-tape Turing machines. This is a fixed-power hypothesis in the spirit of the Satisfiability Hypothesis (SH) of Stearns and Hunt (1990), which rules out, for every fixed *ε* > 0, an algorithm for satisfiability of formulas in conjunctive normal form that runs in time 2 to the power *s*<sup>1−*ε*</sup> on formulas of *s* bits. SH implies `SATHard`, because a formula of *s* bits is rewritten in polynomial time as a formula with at most three literals per clause and *O*(*s*) variables and clauses. The MIT Hardness Group shows that SH is equivalent to the weak form of the Exponential Time Hypothesis that rules out time 2<sup>*O*(*n*<sup>1−*ε*</sup>)</sup> for 3-SAT with *n* variables; see [Literature](#literature).

The results concern the input format described under *Terminology*. They do not cover polyhedra with a face of four or more sides, polyhedra with an irrational area triangular face, polyhedra with real coordinates, surfaces with a boundary such as convex caps, other encodings, or nets counted up to congruence. A net here is always an edge unfolding; developments that are connected but do not come from a cut tree are not considered.

**Relation to an open question.** Bern, Demaine, Eppstein, Kuo, Mantler and Snoeyink (2003) ask for the complexity of deciding whether a given triangulated polyhedron has an edge unfolding; see [Literature](#literature). The theorems here answer part of that question. Every input here is a triangulated polyhedron, so a procedure that decides the question for all triangulated polyhedra also decides it for these inputs. The problem is therefore NP-hard, already for convex polyhedra, both for nets and for strict nets. This last step is a remark about the theorems and is not itself formalized. The question is not settled in full. Membership in NP is proved only for the inputs defined under [Terminology](#terminology), in which every face has rational area. No upper bound is proved for polyhedra with an irrational area face or for nonconvex polyhedra. The theorems say nothing about convex caps, or about strong NP-hardness, which Abel and Demaine prove for orthogonal polyhedra.

## The reduction, step by step

Hardness is proved by a reduction from counting the satisfying assignments of a Boolean formula. It has two stages. First, the formula is turned into a list of positive integers, the *weights*, with a target *T*, such that the satisfying assignments correspond one to one to the sets of weights that add up to *T*, and such that all weights together add up to 3*T*. Second, the weights are built into one rational convex polyhedron *P*, whose nets are counted.

The animation shows the second stage on a small instance with the six weights 3, 2, 6, 3, 4, 6 and *T* = 8. These weights are chosen for legibility and do not come from a formula. The time given with each step is the position in the video of the picture below it.

**Opening slides (0:00 to 0:40).** The first slide names this repository and states what is proved. The second names the starting point of the reduction, subset sum over the integers: given positive integers and a target *T*, do some of them add up to exactly *T*? Its decision version is known to be NP-complete, and its counting version is known to be #P-complete. In Lean, the NP-hardness and the #P-hardness of unfolding are proved by reduction from subset sum, with the subset-sum instances built from Boolean formulas as described at the beginning of this section. Containment in NP and #P is proved separately.

![The title slide](images/00a-title.jpg)

![The starting point: subset sum](images/00b-subset-sum.jpg)

**1. The question (0:52).** Can some of the six weights add up to exactly *T* = 8? Together they add up to 24, which is 3*T*; the first stage always arranges this. It matters because a subset then adds up to *T* exactly when the remaining weights add up to 2*T*, and the top face will test both conditions, one at its left corner and one at its right corner (steps 11 to 15). The strip at the top stays on screen up to the counting slide. Later it shows the chosen subset in blue and its total.

![The subset-sum instance](images/01-question.jpg)

**2. The polyhedron (1:01).** From the weights we build one convex polyhedron *P*. Its vertices have rational coordinates, and its faces are rational area triangles. Its *top face* (yellow) is where the weights are embedded. The rest of *P* is the same for every instance: 901 vertices and 1,797 faces. Most of them lie in 13 small clusters, the *cells*, each a copy of a 71-vertex cap that has no net. The cells leave the rest of *P* very little freedom in how it can unfold. For *N* weights, *P* has 901 + *N* vertices, 1,798 + 2*N* faces and 2,697 + 3*N* edges. The picture is drawn with the heights exaggerated.

![The polyhedron, with exaggerated heights](images/02-polyhedron.jpg)

**3. The squeeze (1:13).** The actual *P* is made almost perfectly flat by squeezing together, along the vertical axis, an *upper cap* and a *lower cap* that meet along a *rim*. After the squeeze it is still a rational convex polyhedron. The squeeze is what makes the proof possible: in a nearly flat polyhedron, whether two tiles overlap is governed by an explicit first-order formula.

![The squeezed polyhedron](images/03-squeezed.jpg)

**4. Cutting and unfolding (1:19).** An edge unfolding cuts *P* along a cut tree (purple) and lays the faces flat. In this one, the upper cap stays in place and the lower cap opens into six flaps that turn over across the rim.

![The lower cap opens into six flaps](images/04-flaps.jpg)

**5. A net (1:35).** The result is flat, and no two tiles overlap. The cuts form a tree that reaches every vertex of *P*. Where a branch of the tree ends at a vertex (one such end is circled), the cut opens only by the curvature at that vertex, which is impossible to discern at this resolution. The cut pattern for the fixed part of *P* is the one recorded in the Lean proof (`e0` in `ConvexUnfolding/Nets/Canonical/Canonical.lean`), and the layout is computed from the vertex table of the sources. Whether *P* has a net at all is decided inside the top face.

![The net of the polyhedron](images/05-net.jpg)

**6. The top face (1:47).** Each weight is a vertex of *P* inside the top face. We call these vertices *sources*. The two lower corners of the face are the *left corner* and the *right corner*.

![The top face with one vertex for each weight](images/06-top-face.jpg)

**7. A dart in a sheet of paper (2:21).** The construction borrows a picture from paper folding. A *dart* is a tapered pleat. The two sides of the orange wedge are fold lines, drawn in the notation of paper folding: dash-dot for a mountain fold, where the crease forms a ridge, and dashes for a valley fold, where it forms a trough. Folded shut along them, the dart hides the wedge, the two creases meet in one seam, and the bottom edge of the sheet bends by the angle of the wedge. Unfolded again, the wedge comes back and the edge is straight. The box under the sheet shows the bottom edge seen edge-on and enlarged. Each of its two dots is a crease seen end-on, and the paper runs up to the mountain fold, back under itself to the valley fold, and on. A weight becomes a dart, and the angle of each dart is proportional to its weight. The one drawn is the dart of the weight 6.

![A dart in a sheet of paper](images/07-paper-dart.jpg)

**8. A source is a raised vertex (2:33).** A source is raised very slightly above the face. Around a raised vertex, the angles of the faces add up to less than 360°. The shortfall is the *curvature* of the vertex, and the construction makes it proportional to the weight. The video writes the curvature of a source of weight *w* as *w*δ, for one fixed small angle δ, and from step 10 onward it counts all angles in multiples of δ. The height is enormously exaggerated in the picture. The gray grid is the plane of the face, and the light blue surface is the face with its raised vertex. The vertical line with the right angle is the height of the raised vertex above that plane, and the dashed lines on the grid show where the creases would lie if the face were flat.

![A raised vertex](images/08-raised-vertex.jpg)

**9. A cut must reach it (2:49).** A vertex with positive curvature cannot be pressed flat. One edge at the vertex has to be cut, and inside the top face the cuts from a source lead to one of the corners. When the faces are laid flat, the cut opens by exactly the curvature of the source.

![The cut from the vertex to a corner opens](images/09-cut-opens.jpg)

**10. A dart (2:54).** Seen from above, the opening is a wedge whose angle is proportional to the weight. This is the *dart* of step 7, now on *P* itself. When a dart opens toward a corner, the side of the top face above that corner swings outward by the same angle. The dashed outline in the picture is the face before the cut: the left corner and the bottom edge still lie on it, and the right side has swung out past it by the angle of the wedge.

![An open dart](images/10-dart.jpg)

**11. Room on each side (3:07).** The rest of *P* unfolds around the top face. It leaves room for the left side to swing out by *T* and for the right side by 2*T*, and no more. In the proof, the limits come from three further vertices, the *baseline vertices*, whose heights are computed from *T* (`baselineRelief` in `ConvexUnfolding/Nets/Heights/ReliefSelection.lean`). The green frame in the video, with the gray area outside it, is a schematic stand-in for this.

![The room that the rest of the polyhedron leaves](images/11-room.jpg)

**12. Choosing a subset (3:25).** Choose a subset of the weights (blue). Its darts open toward the left corner, and all the others toward the right corner. Each dart opens by an angle proportional to its weight, and the openings at a corner add up. The total at a corner is its *load*.

![The darts open one by one](images/12-darts-open.jpg)

**13. A subset that adds up to *T* (3:32).** With the subset 3 + 2 + 3 = 8, the left side has swung out by exactly *T* and the right side by exactly 2*T*. The top face fits, and the unfolding is a net.

![Both sides arrive exactly at their limits](images/13-fits.jpg)

**14. A subset that is too light (3:44).** Without the weight 2, the subset adds up to 6. The left side stops short, and the right side needs 18, which is more than 2*T* = 16. Two tiles overlap.

![A subset that is too light](images/14-too-light.jpg)

**15. A subset that is too heavy (4:01).** With the weight 4 added, the subset adds up to 12, and the left side needs more than *T* = 8. Again two tiles overlap. Because all weights together are 3*T*, a subset fits exactly when it adds up to *T*. So *P* has a net exactly when some subset of the weights adds up to *T* (`h2a_of_rejections` in `ConvexUnfolding/Nets/Fibers/H2Assembly.lean` for the limits on the loads).

![A subset that is too heavy](images/15-too-heavy.jpg)

**16. More than one net for one subset (4:32).** Two darts that run to the same corner, one after the other, can share a cut. The loads do not change, but the unfolding is a different one. In *P* the weights come in triples, each triple contains exactly one such pair, and each pair can be cut in exactly two ways that occur in nets (`three_doublet_trees` in `ConvexUnfolding/Nets/Fibers/DoubletClassification.lean`).

![Two darts that share a cut](images/16-shared-cuts.jpg)

**17. Counting (4:36 to 5:16).** For *r* triples, the number of nets of *P* is 2<sup>*r*</sup> · *G* · (the number of subsets that add up to *T*). Here *G* is the number of ways to cut the rest of *P* that the proof accepts. It is at least 1, and it is computed in polynomial time by testing every cut pattern of the 2,697 edges of the rest of *P*, which is a fixed number of patterns, however large. The factor 2<sup>*r*</sup> · *G* is therefore a positive number that a polynomial-time machine computes, and this is a many-one counting reduction. The same holds for strict nets, with a factor of their own. The equation is `all_mask_count` in `ConvexUnfolding/Nets/Fibers/AllMaskCount.lean`, and the two reductions are `weak_reduction` and `strong_reduction` in `ConvexUnfolding/Nets/Assembly/Classification.lean`.

![The counting formula](images/17-counting.jpg)

**18. What has been shown (5:16 to 5:50).** Deciding whether a convex polyhedron has a net is NP-complete, counting its nets is #P-complete, and likewise for strict nets, under the assumptions that this slide lists. The input is a convex polyhedron with rational vertex coordinates whose faces are rational area triangles, written in binary. A net is an edge unfolding, with cuts along edges only, in which no two faces overlap. A strict net is a net whose faces touch only where they are still joined. Different sets of cut edges count as different nets, even if the flat shapes are congruent. #P-completeness is with respect to many-one counting reductions. These conventions are defined under [Terminology](#terminology).

![The result and its assumptions](images/18-result.jpg)

**19. Running time (5:50 to 6:31).** The last slide states the running-time bounds. Assume the Satisfiability Hypothesis. Then, for a rational convex polyhedron with *F* rational area triangular faces that is written with *L* bits, neither deciding whether a net exists nor counting the nets is possible in time 2<sup>*O*(*F*<sup>*α*</sup>)</sup> for any fixed *α* < 1, or in time 2<sup>*O*(*L*<sup>*α*</sup>)</sup> for any fixed *α* < 1/3. Without any hypothesis, both can be done in time 2<sup>*O*(*L*/log *L*)</sup>. The same bounds hold for strict nets. The exact statements, and the form of the hypothesis that the theorems use, are under [Statements](#statements).

![The running-time bounds](images/19-running-time.jpg)

### From a formula to the weights

The first stage is arithmetic. Each clause of the formula is rewritten as a chain of OR gates with new variables. Numbers are then written in base 8 with one digit for each variable and each clause. Every variable gets a "true" row and a "false" row, and every clause gets two slack rows, so that a set of rows adds up to the target, digit by digit and without carries, exactly when it describes a satisfying assignment. One more weight, which belongs to no solution, makes the total three times the target. Finally each weight *w* is padded to a triple (*Q*·4<sup>*j*</sup>, *w*, 2*Q*·4<sup>*j*</sup>), which forces the first weight of a triple to the left corner and the last to the right corner, and leaves the middle one to record one bit (`ConvexUnfolding/Formula/CountingCNF.lean`, `ConvexUnfolding/Formula/CountingSimplePadding.lean`).

For the formula (*x*<sub>1</sub> ∨ ¬*x*<sub>2</sub> ∨ *x*<sub>3</sub>) ∧ (¬*x*<sub>1</sub> ∨ *x*<sub>2</sub> ∨ *x*<sub>3</sub>), which has six satisfying assignments, this gives 47 triples and 141 sources. The target *T* has 57 decimal digits, and *P* has 1,042 vertices, 2,080 faces and 3,120 edges. Its number of nets is 2<sup>47</sup> · *G* · 6.

### What the proof has to show

The walkthrough above shows the easy direction: a subset that adds up to *T* gives nets. The work is in the converse, that every net of *P* arises in this way. The Lean development shows that in every net the rest of *P* is cut in one of the accepted ways, that the cuts in the top face send every source to the left or the right corner, that the loads respect the two limits, and that each pair of darts is cut in one of its two ways. Most of the 4,113 source files are finite certificates in exact integer and rational arithmetic for these statements about the one concrete polyhedron. The Lean kernel evaluates each of them.

### Simplifications in the video

The motion of the top face is computed from a small model of it, with the curvatures exaggerated to about two degrees per unit of weight. In *P* itself they are smaller than 2<sup>−600</sup>, and no overlap would be visible. The sheet of paper in step 7 is an analogy and not a part of *P*. The net in step 5 is drawn in the limit of a perfectly flat polyhedron. The green frame and the gray area in steps 11 to 16 stand for the rest of *P* and are not its actual shape.

## Provenance

AI assistance is acknowledged. The reduction and the methodology of the proof were designed by the author, Robert D. Barish, who directed the project. The author also repaired parts of the proof himself, over repeated rounds of Lean verification. The gadgets of the reduction were found by an AI-assisted search that used GPT-6 Astra and GPT-6.2 Astra (OpenAI) together with Claude Opus 5.5 and Claude Fable 5.2 (Anthropic). Claude Opus 5.5, Claude Fable 5.2, GPT-6 Astra, and GPT-6.2 Astra assisted in the Lean 4 formalization under the direction of the author. The library in `Complexity/` comes from the author's earlier formalization of the Cook–Levin theorem, whose README describes how it was written (see [Literature](#literature)). Most of the formal proof consists of certificates, such as coordinate tables and the checks of their rows, that the Lean 4 kernel verifies by evaluation. The programs that produced the certificate data and coordinate tables are not part of this repository; the files they produced are checked by the Lean kernel like all other files. Some comments in the sources mention these programs and the design notes of the proof, which are not part of this repository either. Claude Opus 5.5 was subsequently tasked with restructuring these certificates so that the complete proof replays faster: table lookups go through balanced trees, values that recur are tabulated once, and rational arithmetic is replaced by fraction-free arithmetic on natural numbers. Each faster check is proved in Lean to agree with, or to imply, the check it replaces, and no statement was changed. The documentation, including this README, its pictures and the video, was prepared with the assistance of Claude Fable 5.2 at the request of the author.

## Literature

- Robert D. Barish, *Counterexamples to Dürer's conjecture and its flat variants*, registered as PALOMAR-2026-11-27-000021, version 5, constructs convex polyhedra without a net. This project uses the same 71-vertex cap and the same kind of first-order analysis of nearly flat polyhedra. [Registry record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-27-000021&version=5) · [Source](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4)
- Robert D. Barish, *NP-completeness of SAT, 3-SAT and their variants (the Cook–Levin theorem) in Lean 4*, registered as PALOMAR-2026-10-02-000013, version 2, supplies the machine model, the class NP, the reductions and the Cook–Levin theorem on which the completeness statements here rest. The directory `Complexity/` holds the 73 files of that formalization, at commit `5b2a587`, that the proofs here use. Of these, 71 are unchanged, and the other two (`Nondeterministic.lean`, `StackTableauEmitter.lean`) have three added declarations that name existing equations. [Registry record](https://palomar-registry.org/entry?id=PALOMAR-2026-10-02-000013&version=2) · [Source](https://github.com/RBarish-UTokyo/NPCompleteness-Lean4)
- Marshall Bern, Erik D. Demaine, David Eppstein, Eric Kuo, Andrea Mantler and Jack Snoeyink, *Ununfoldable Polyhedra with Convex Faces*, Computational Geometry: Theory and Applications 24(2), 2003, pages 51–62, ask for the complexity of deciding whether a given triangulated polyhedron has an edge unfolding. The statements here answer part of that question, as described under [Statements](#statements). [arXiv:cs/9908003](https://arxiv.org/abs/cs/9908003)
- Zachary Abel and Erik D. Demaine, *Edge-Unfolding Orthogonal Polyhedra is Strongly NP-Complete*, CCCG 2011, prove hardness of the decision problem for orthogonal polyhedra, which are not convex. [Authors' paper page](https://erikdemaine.org/papers/UnfoldingComplexity_CCCG2011/)
- Erik D. Demaine, Martin L. Demaine, Anna Lubiw and Joseph O'Rourke, *Examples, Counterexamples, and Enumeration Results for Foldings and Unfoldings between Polygons and Polytopes* (2000), study the numbers of cuttings and gluings. [arXiv:cs/0007019](https://arxiv.org/abs/cs/0007019)
- OpenAI, *The Exponential Time Hypothesis is False* (October 2026), and the MIT Hardness Group, Josh Brunner, Erik D. Demaine, Fabian Frei, Timothy Gomez, Markus Hecher, Jeffery Li and Jayson Lynch, *ETH is Dead, Long Live SH* (November 2026), are the background for stating the lower bounds under an explicit hypothesis on fixed power savings. [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026) · [arXiv:2611.02650v2](https://arxiv.org/abs/2611.02650v2)
- Richard E. Stearns and Harry B. Hunt III, *Power indices and easier hard problems*, Mathematical Systems Theory 23 (1990), state the Satisfiability Hypothesis.

## Repository

The project has 4,113 Lean files with about 735,000 lines and no external packages. The namespaces `ConvexUnfolding.SectionA` to `ConvexUnfolding.SectionK` name eleven parts of the development and have no further meaning.

| Path | Contents |
| --- | --- |
| `Challenge.lean` | The six statements with all their definitions, on Lean core only, and with the proofs left open |
| `Solution.lean` | The entry point that imports the proofs |
| `comparator.json` | The six compared declarations and the three permitted axioms |
| `formalization.yaml` | Metadata for the Palomar registry |
| `Complexity/` | The Turing-machine model, the class NP, the reductions and the Cook–Levin theorem, from the author's earlier formalization (see [Literature](#literature)) |
| `ConvexUnfolding/Input/` | The input format: binary words, their parser, and the validation of the convex hull, its faces and its edges |
| `ConvexUnfolding/Development/` | Unfolding in exact rational arithmetic, the overlap test, the checkers for nets and strict nets, and the enumeration algorithm (`MaskUpper.lean`) |
| `ConvexUnfolding/Machines/` | The Turing-machine programs that run the parser and the checkers, their clocks, and the counting classes |
| `ConvexUnfolding/Formula/` | From a Boolean formula to the weights: the source problem, its hardness, and the compiler (`CountingCNF.lean`, `CountingSimplePadding.lean`) |
| `ConvexUnfolding/Polyhedron/` | The construction of *P*: its coordinates as rational circuits, the fixed part, and the sources |
| `ConvexUnfolding/Nets/` | The nets of *P*. `Assembly/Classification.lean` has the two classification theorems, and `Assembly/Inverse.lean` and `Assembly/ForwardGeometry.lean` lead from a net to a solution and back. `Canonical/` holds the accepted cut pattern of the rest of *P* and its checks, `Fibers/` the counting, and `Tables/` most of the certificates |
| `ConvexUnfolding/Bounds/` | The polyhedron *P* as a query and its sizes (`QuerySemantics.lean`, `QueryBits.lean`, `FaceBound.lean`), the transfer to 3-SAT (`SATProfile.lean`), and the running-time bounds (`FineGrainedResults.lean`, `BitRate.lean`) |
| `ConvexUnfolding/Util/` | Tables and list tools for evaluation in the kernel |
| `images/`, `video/` | The pictures and the animation used in this file |

## Checking

The toolchain is `leanprover/lean4:v4.35.0-rc2`. From the root of the repository:

```sh
lake build Challenge Solution
lake comparator --config=comparator.json
```

`Challenge.lean` builds with exactly six `sorry` warnings, one for each open statement. The proofs use no axioms other than `propext`, `Classical.choice` and `Quot.sound`.

The proof is large, and most of it consists of certificates that the kernel checks by evaluation. The following checks were run on this source on a two-core machine on December 22, 2026.

- A clean build of `Challenge` and `Solution` from this source succeeds. It takes about 3.7 hours of processor time.
- On the complete exported proof, the statements of `Challenge.lean` and of the proofs agree, and the proofs use only the three axioms.
- The default Lean kernel accepts the complete exported proof in about 3.1 hours on one thread.
- The independent kernel con-ron accepts the complete exported proof in about 54 minutes with two workers.

License: Apache-2.0, see `LICENSE`.
