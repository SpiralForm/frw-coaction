(* ::Package:: *)

(* ::Subsection:: *)
(*FRW one-loop n-gon graphs: tubes, the two bases (cycles + cocycles), the physical
  integrand and its expansion, in both the partial-fractioned and the compact forms.*)


(* Companion to frwbasis.m (FRW chains); every name is the cyclic analogue with a "Loop"
   suffix.  The graph is the one-loop n-gon: vertices 1..n on a CYCLE, edges
   e_i = (i, i+1 mod n) for i = 1..n, so e_n = (n,1) closes the loop.  Tubes are ARCS of
   the cycle (and the full graph); a decorated graph carries a decoration on each of the
   n edges.

   Kinematics:
     x[v]             integrated energy of vertex v               (v = 1..n)
     Subscript[X,v]   external energy X_v
     Subscript[Y,a,b] energy of edge e_i, labelled by its two sites {a,b}={i,i+1 mod n}
     Subscript[\[Alpha],v]  twist exponent;  alS[S] = Sum of alpha over a vertex set S

   A decorated graph g is a length-n list of edge decorations from
     "="  pinched / DOUBLE edge,   ">"  oriented i->(i+1),   "<"  oriented (i+1)->i,   "."  broken.

   Main functions (chain name -> loop name):
     aDec        -> aDecLoop[n]            decorated n-gons with NO inner cycle after merging
                                            "=" edges (the basis index; > 3^n-2, e.g. 10 at n=2)
     ContourBasis-> ContourBasisLoop[n]    cycle basis     g -> GammaCycleLoop[g]
     IntegrandBasis-> IntegrandBasisLoop[n] cocycle basis  g -> PhiFormLoop[g]
     PhiForm     -> PhiFormLoop[g]         cocycle phi_g (dlog top-form)
     GammaCycle  -> GammaCycleLoop[g]      cycle gamma_g = delta_{C_g}(Delta_g)
     FormRational-> FormRationalLoop[g]    the integrand of one graph g (all types)
     PhysIntegrandExpand-> PhysIntegrandExpandLoop[n]  Sum_g (-1)^#broken phi[g]   (3^n-2 terms)
     PhysWavefunction-> PhysWavefunctionLoop[n]        = expansion /. phi[g]->FormRationalLoop[g]
     PhysIntegrand   -> PhysIntegrandLoop[n]           = PhysTwistLoop[n] * PhysWavefunctionLoop[n]
     PhysWavefunctionMaxTubings-> PhysWavefunctionMaxTubingsLoop[n]  COMPACT (n*Catalan(n-1) terms)
     PhysIntegrandMaxTubings   -> PhysIntegrandMaxTubingsLoop[n]     = PhysTwistLoop * the above
     PhysTwist   -> PhysTwistLoop[n]
     PhysCoeffRule -> PhysCoeffLoop[g]     conjectural coefficient c_g of gamma_g in gamma_phys
     PhysContourExpand -> PhysContourExpandLoop[n]
                                            gamma_phys = Sum_g PhysCoeffLoop[g] gamma[g]
     pinchGammaRatio -> PinchGammaRatioLoop[g]
                                            Gamma normalization of the regions of gamma_g
     loopzid[n]                           loop-identification and total-energy gauge rules
     LoopCounts[n]                          the various counts (basis, expanded, compact)

   The integrand of an oriented/broken graph is the old-fashioned-perturbation-theory time
   integral (it carries the loop's DOUBLED-edge total energies Sum_v x_v + 2 Y_e that no plain
   tube product has).  Verified against the bubble eq. (2.49) of arXiv:1709.02813 times the edge
   numerator (2 Y_{1,2})(2 Y_{2,1}).
*)


(* alS is defined in frwbasis.m (loaded first); duplicate removed 2026-07-28 *)


(* ::Subsubsection:: *)
(*loop kinematics in z-space:*)


(* The bar of i is i+2n.  Gluing the loop imposes z_{i+2n}=z_i+1; the two
   explicit rules fix the total-energy gauge z_1=0 and z_{2n+1}=1.  Apply
   with //. when labels above 4n have first been reduced recursively. *)
loopzid[n_Integer] := {
  Subscript[z, 1] -> 0,
  Subscript[z, 2 n + 1] -> 1,
  Subscript[z, i_Integer] /; 2 n + 1 < i <= 4 n :>
    Subscript[z, i - 2 n] + 1
};


(* ::Subsubsection:: *)
(*the n-gon: vertices, edges, tubes (arcs):*)


LoopVerts[n_Integer] := Range[n];

(* edge e_i connects vertex i and the next vertex around the cycle *)
LoopEdge[i_Integer, n_Integer] := {i, Mod[i, n] + 1};
LoopEdges[n_Integer] := LoopEdge[#, n] & /@ Range[n];

(* a vertex set S is an ARC (connected cyclic run); the full and empty sets are arcs *)
ArcQ[S_List, n_Integer] := Module[{c},
  If[Length[S] == 0 || Length[S] == n, Return[True]];
  c = Sort[S];
  Count[Table[Mod[c[[Mod[k, Length[c]] + 1]] - c[[k]], n], {k, Length[c]}], g_ /; g != 1] == 1];

(* all proper arcs (1..n-1 vertices) plus the full graph *)
LoopTubes[n_Integer] := LoopTubes[n] = Append[
   DeleteDuplicates@Flatten[
     Table[Sort[Mod[Range[s - 1, s + k - 2], n] + 1], {s, n}, {k, n - 1}], 1],
   Range[n]];


(* ::Subsubsection:: *)
(*tube polynomial and edge incidence:*)


(* "...Loop" so they never collide with frwbasis.m's interval-based TubeCrossesQ/TubeEncirclesQ *)
TubeCrossesQLoop[tube_List, {u_, v_}]   := Xor[MemberQ[tube, u], MemberQ[tube, v]];
TubeEncirclesQLoop[tube_List, {u_, v_}] := MemberQ[tube, u] && MemberQ[tube, v];

(* B_tau = Sum_{v in tau}(x_v + X_v) + Sum_{edges crossing tau} Y_e.  A proper arc crosses its
   two boundary edges; the full graph crosses none. *)
LoopTubePoly[tube_List, n_Integer] :=
  Sum[x[v] + Subscript[X, v], {v, tube}] +
  Sum[If[TubeCrossesQLoop[tube, LoopEdge[i, n]], Subscript[Y, i, Mod[i, n] + 1], 0], {i, n}];


(* ::Subsubsection:: *)
(*decorated graphs and allowed tubes:*)


(* the basis index: all decorated n-gons with NO inner cycle after contracting "=" edges
   (so {"=",">"} and the closed flows are excluded).  Still larger than the 3^n-2 physical set. *)
aDecLoop[n_Integer] /; n >= 2 := Select[Tuples[{"=", ">", "<", "."}, n], ! InnerCycleQLoop[#] &];

(* a tube stays CONNECTED after broken edges are removed: a loop survives ONE broken edge *)
TubeConnectedQLoop[tube_List, g_List] := Module[{n = Length[g], internal},
  internal = Select[Range[n], MemberQ[tube, #] && MemberQ[tube, Mod[#, n] + 1] &];
  Count[g[[internal]], "."] <= Length[internal] - Length[tube] + 1];

(* allowed: connected via non-broken edges AND every crossed edge is "." or oriented with its
   SOURCE inside the tube ( ">" source i ; "<" source i+1 mod n ) *)
TubeAllowedQLoop[tube_List, g_List] := Module[{n = Length[g], e, dec},
  TubeConnectedQLoop[tube, g] &&
  And @@ Table[
    e = LoopEdge[i, n]; dec = g[[i]];
    If[TubeCrossesQLoop[tube, e],
      dec === "." || (dec === ">" && MemberQ[tube, e[[1]]]) || (dec === "<" && MemberQ[tube, e[[2]]]),
      True],
    {i, n}]];

(* two arcs are compatible if nested or disjoint *)
NonCrossingQLoop[S1_List, S2_List] :=
  SubsetQ[S1, S2] || SubsetQ[S2, S1] || Intersection[S1, S2] === {};


(* ::Subsubsection:: *)
(*cut tubings (maximal compatible allowed tubings):*)


CutTubingsLoop[g_List] := CutTubingsLoop[g] = Module[{n = Length[g], allowed, colls, maximalQ},
  allowed = Select[LoopTubes[n], TubeAllowedQLoop[#, g] &];
  colls = Select[Subsets[allowed], (And @@ (NonCrossingQLoop @@ # & /@ Subsets[#, {2}])) &];
  maximalQ[c_] := NoneTrue[Complement[allowed, c], Function[t, And @@ (NonCrossingQLoop[t, #] & /@ c)]];
  Select[colls, maximalQ]];


(* ::Subsubsection:: *)
(*regions (cyclic "=" runs):*)


RegionsLoop[g_List] := Module[{n = Length[g], cuts},
  cuts = Select[Range[n], g[[#]] =!= "=" &];
  If[cuts === {}, Return[{Range[n]}]];
  cuts = Sort[cuts];
  Table[
    Module[{c = cuts[[k]], cn = cuts[[Mod[k, Length[cuts]] + 1]], L},
     L = Mod[cn - c, n]; If[L == 0, L = n];
     Sort[Mod[Range[c, c + L - 1], n] + 1]],
    {k, Length[cuts]}]];

(* a graph has an INNER CYCLE if, after contracting the pinched "=" edges into regions, the
   oriented edges form a directed cycle on the regions -- including a self-loop when an oriented
   edge has both endpoints in one region (e.g. {"=",">"}).  Broken "." edges are cut and never
   close a cycle.  This is forbidden (and generalises the closed flow: with no "=" it is exactly
   all ">" or all "<"). *)
InnerCycleQLoop[g_List] := Module[{n = Length[g], regs = RegionsLoop[g], rof, edges},
  rof[v_] := Position[regs, _?(MemberQ[#, v] &), {1}][[1, 1]];
  edges = DeleteCases[Table[
     Switch[g[[i]],
       ">", DirectedEdge[rof[i], rof[Mod[i, n] + 1]],
       "<", DirectedEdge[rof[Mod[i, n] + 1], rof[i]], _, Null],
     {i, n}], Null];
  AnyTrue[edges, First[#] === Last[#] &] ||
   ! AcyclicGraphQ[Graph[Range[Length[regs]], DeleteCases[edges, e_ /; First[e] === Last[e]]]]];


(* ::Subsubsection:: *)
(*letters and cut geometry:*)


(* On the cut B_csf = 0 each region satisfies Sum_{v in r} x_v = -f_r; f_r is the unique
   combination of tube polynomials equal to Sum_{v in r} x_v + const.  Mirrors RegionLetters. *)
(* the loop is degenerate where the chain is not: for some graphs the cut-tubing tubes do not
   span the vertex energies, so a region letter is not fixed by a single tubing -> Indeterminate. *)
RegionLettersLoop[g_List] := Module[{n = Length[g], csf = First[CutTubingsLoop[g]], Bs, xs, mat, target, sol},
  xs = x /@ Range[n];
  Bs = LoopTubePoly[#, n] & /@ csf;
  mat = Transpose[Table[Coefficient[B, xv], {B, Bs}, {xv, xs}]];
  Table[
    target = Table[Boole[MemberQ[r, v]], {v, n}];
    sol = Quiet@Check[LinearSolve[mat, target], $Failed];
    r -> If[sol === $Failed, Indeterminate, Simplify[sol . (Bs /. Thread[xs -> 0])]],
    {r, RegionsLoop[g]}]];


(* ::Subsubsection:: *)
(*tube order, sign, and the cocycle:*)


TubeOrderLoop[tubes_List] := SortBy[tubes, {-Length[#] &, Min}];

SgnTubingLoop[csf_List, g_List] := Module[{regs = RegionsLoop[g], tubeOf, listA, boxed},
  tubeOf[r_] := First[SortBy[Select[csf, SubsetQ[#, r] &], Length]];
  listA = tubeOf /@ regs;
  boxed = TubeOrderLoop[csf];
  Signature[Flatten[Position[boxed, #] & /@ listA]]];

(* cocycle phi_g = Omega[CheckGamma_g]:  Sum_csf sgn * Wedge[dlog B over tube order], wedged
   with the per-region dlog(x_v / x_min) factors. *)
PhiFormLoop[g_List] := Module[{n = Length[g], regs = RegionsLoop[g], regfactors, tubepart},
  regfactors = Flatten[Table[dlog[x[v]/x[Min[r]]], {r, regs}, {v, Rest[Sort[r]]}]];
  tubepart = Sum[SgnTubingLoop[csf, g]*Wedge @@ (dlog[LoopTubePoly[#, n]] & /@ TubeOrderLoop[csf]),
    {csf, CutTubingsLoop[g]}];
  If[regfactors === {}, tubepart, Wedge[tubepart, Wedge @@ regfactors]]];

(* phi_g as a list of terms {sgn_csf, {f_1,...,f_n}}, mirroring PhiFormLoop without Wedge simplification *)
PhiFormListLoop[g_List] := Module[{n = Length[g], regs = RegionsLoop[g]},
  Table[{SgnTubingLoop[csf, g],
    Join[LoopTubePoly[#, n] & /@ TubeOrderLoop[csf],
         Flatten[Table[x[v]/x[Min[r]], {r, regs}, {v, Rest[Sort[r]]}]]]},
    {csf, CutTubingsLoop[g]}]];


(* ::Subsubsection:: *)
(*cycle basis:  gamma_g = delta_{C_g}(Delta_g)*)


GammaCycleLoop[g_List] := <|
  "graph" -> g,
  "tubings" -> CutTubingsLoop[g],
  "signs" -> (SgnTubingLoop[#, g] & /@ CutTubingsLoop[g]),
  "degenerate" -> Length[CutTubingsLoop[g]] > 1,
  "regions" -> RegionsLoop[g],
  "letters" -> RegionLettersLoop[g],
  "cycle" -> Sum[SgnTubingLoop[csf, g]*deltaC[TubeOrderLoop[csf]], {csf, CutTubingsLoop[g]}][Delta[g]]
|>;


(* ::Subsubsection:: *)
(*the two bases, indexed by aDecLoop[n] (includes "=" / double edges; 4^n > 3^n-2):*)


ContourBasisLoop[n_Integer] := Association[# -> GammaCycleLoop[#] & /@ aDecLoop[n]];
IntegrandBasisLoop[n_Integer] := Association[# -> PhiFormLoop[#] & /@ aDecLoop[n]];


(* ::Subsubsection:: *)
(*physical-contour coefficients:*)


(* c_g = W(alpha_[1,n]) times the finite sum over the allowed layerings.
   A layer assignment is onto {1,...,m}; every arrow points strictly from a
   lower layer to a higher layer, while a broken edge imposes no condition.
   The full loop remains intact: in particular, an arrow on e_n=(n,1) is
   included in the same test as every other arrow.  Each noninitial layer
   contributes Wbar of the union of that layer and all later layers. *)
PhysCoeffLoop[g_List] /; MemberQ[aDecLoop[Length[g]], g] :=
  PhysCoeffLoop[g] = Module[{n = Length[g], regs = RegionsLoop[g], regionOf, validQ, layers},
    regionOf[v_] := First@First@Position[regs, _?(MemberQ[#, v] &)];
    validQ[layers_List] := Sort[DeleteDuplicates[layers]] === Range[Max[layers]] &&
      And @@ Table[
        Switch[g[[i]],
          ">", layers[[regionOf[i]]] < layers[[regionOf[Mod[i, n] + 1]]],
          "<", layers[[regionOf[i]]] > layers[[regionOf[Mod[i, n] + 1]]],
          _, True],
        {i, n}];
    Sum[
      (2 Pi I)^(Length[regs] - Max[layers]) WW[alS[Flatten[regs]]]
        Product[
          WWb[alS[Flatten[Pick[regs, Boole[# >= j] & /@ layers, 1]]]],
          {j, 2, Max[layers]}],
      {layers, Select[Tuples[Range[Length[regs]], Length[regs]], validQ]}]];

(* The pure close-chain periods multiply the actual cycles by one Gamma ratio
   per cyclic region.  This reduces to one for singleton regions and treats the
   all-"=" loop as one region, unlike the chain-only pinchGammaRatio. *)
PinchGammaRatioLoop[g_List] /; MemberQ[aDecLoop[Length[g]], g] :=
  Product[
    Product[Gamma[1 + Subscript[\[Alpha], v]], {v, r}]/Gamma[1 + alS[r]],
    {r, RegionsLoop[g]}];

PhysContourExpandLoop[n_Integer] :=
  Sum[PhysCoeffLoop[g]*gamma[g], {g, aDecLoop[n]}];


(* ::Subsubsection:: *)
(*the integrand of one graph g (the replacement phi[g] -> integrand):*)


(* effective vertex energies + arrow time-ordering constraints for an oriented/broken graph *)
LoopGraphEnergiesConstraints[g_List] := Module[{n = Length[g], eps, cons = {}, u, w, y},
  eps = Table[Subscript[X, v] + x[v], {v, n}];
  Do[u = i; w = Mod[i, n] + 1; y = Subscript[Y, u, w];
     Switch[g[[i]],
       ".", eps[[u]] += y; eps[[w]] += y,
       ">", eps[[u]] += y; eps[[w]] -= y; AppendTo[cons, {u, w}], (* eta_w > eta_u *)
       "<", eps[[w]] += y; eps[[u]] -= y; AppendTo[cons, {w, u}]],(* eta_u > eta_w *)
    {i, n}];
  {eps, cons}];

(* old-fashioned-perturbation-theory time integral over eta_v <= 0: sum over the linear
   extensions of the arrow partial order of Prod_k 1/(partial energy sum).  Signless (the
   (-1)^#broken sits in PhysIntegrandExpandLoop).  A closed flow has no linear extension -> 0. *)
loopOFPT[g_List] := Module[{n = Length[g], eps, cons, ok, sel},
  {eps, cons} = LoopGraphEnergiesConstraints[g];
  ok[p_] := AllTrue[cons, Position[p, #[[1]]][[1, 1]] < Position[p, #[[2]]][[1, 1]] &];
  sel = Select[Permutations[Range[n]], ok];
  Together@Sum[Product[1/Sum[eps[[perm[[j]]]], {j, k}], {k, n}], {perm, sel}]];

(* FormRationalLoop[g] = the integrand of graph g, for ALL decorations:
     - oriented/broken (no "="): the OFPT time integral loopOFPT[g] (carries the doubled poles);
     - with pinched "=" (double edges): the rational coefficient of the dlog cocycle PhiFormLoop[g],
       Det[d log f_i / d x_j], exactly as the chain FormRational. *)
FormRationalLoop[g_List] := FormRationalLoop[g] = If[FreeQ[g, "="],
  loopOFPT[g],
  Module[{n = Length[g], vars = x /@ Range[Length[g]]},
   Total[#[[1]]*Det[Outer[D[Log[#1], #2] &, #[[2]], vars]] & /@ PhiFormListLoop[g]]]];


(* ::Subsubsection:: *)
(*physical integrand: expansion, partial-fractioned and compact forms:*)


(* twist u_G = Prod_v x_v^alpha_v *)
PhysTwistLoop[n_Integer] := Product[x[v]^Subscript[\[Alpha], v], {v, n}];

(* the 3^n - 2 physical decorations: each edge ">","<","." minus the two closed flows
   (= the inner-cycle graphs with no "=") *)
PhysDecLoop[n_Integer] := Select[Tuples[{">", "<", "."}, n], ! InnerCycleQLoop[#] &];

(* abstract expansion of the physical integrand into the graph basis (draft eq. (2.85)):
   Sum over the 3^n - 2 physical graphs of (-1)^#broken phi[g]. *)
PhysIntegrandExpandLoop[n_Integer] := Sum[(-1)^Count[g, "."]*phi[g], {g, PhysDecLoop[n]}];

(* partial-fractioned wavefunction: the expansion with phi[g] -> FormRationalLoop[g].  3^n-2 terms. *)
PhysWavefunctionLoop[n_Integer] := PhysIntegrandExpandLoop[n] /. phi[g_] :> FormRationalLoop[g];

(* physical integrand u_G * wavefunction (no d^n x measure) *)
PhysIntegrandLoop[n_Integer] := PhysTwistLoop[n]*PhysWavefunctionLoop[n];


(* COMPACT (maximal-tubing) form: cut each of the n loop edges e_c, opening the n-gon into a
   Hamiltonian path; sum the chain max-tubings of that path (loop tube polynomials) over the
   doubled total energy B_full + 2 Y_{e_c}.  n * Catalan(n-1) terms (2 at the bubble, 6 at the
   triangle), with the edge numerator Prod_e 2 Y_e; equals PhysWavefunctionLoop.  For the bubble
   this is eq. (2.49)-(2.50) of arXiv:1709.02813. *)
loopBrackets[i_, i_] := {{{i, i}}};
loopBrackets[i_, j_] := Module[{res = {}},
  Do[Do[Do[AppendTo[res, Join[{{i, j}}, L, R]], {R, loopBrackets[k + 1, j]}], {L, loopBrackets[i, k]}], {k, i, j - 1}];
  res];

PhysWavefunctionMaxTubingsLoop[n_Integer] := Module[{numer, Bfull, pathVerts},
  numer = Product[2 Subscript[Y, i, Mod[i, n] + 1], {i, n}];
  Bfull = LoopTubePoly[Range[n], n];
  pathVerts[c_] := Mod[Range[c, c + n - 1], n] + 1;
  Sum[
    With[{pv = pathVerts[c], Yc = Subscript[Y, c, Mod[c, n] + 1]},
     Sum[numer/(Product[LoopTubePoly[Sort[pv[[Range[t[[1]], t[[2]]]]]], n], {t, T}] (Bfull + 2 Yc)),
       {T, loopBrackets[1, n]}]],
    {c, n}]];

PhysIntegrandMaxTubingsLoop[n_Integer] := PhysTwistLoop[n]*PhysWavefunctionMaxTubingsLoop[n];


(* ::Subsubsection:: *)
(*counts (mirrors the chain bookkeeping):*)


LoopCounts[n_Integer] := <|
  "basis (aDecLoop, no inner cycle)" -> Length[aDecLoop[n]],
  "physical graphs (3^n-2)" -> Length[PhysDecLoop[n]],
  "expanded terms" -> Length[PhysIntegrandExpandLoop[n]],
  "compact terms (n*Catalan(n-1))" -> n*Length[loopBrackets[1, n]]
|>;
