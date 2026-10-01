(* ::Package:: *)

(* ::Subsection:: *)
(*FRW chain graphs: cycle basis, function basis, and physical-contour coefficients*)


(* Companion to the FRW coaction draft (McLeod, Pokraka, Ren) and to the Lam
   (arXiv:2412.06705) derivation of the contour-basis coefficients.
   Chains only. Vertices 1..n; edge i connects sites i, i+1.

   Decorated graphs g are lists of n-1 edge decorations from
     "="  pinched,  ">"  oriented right (1->2),  "<"  oriented left,  "."  broken.
   Kinematic variables: x[i] (energies), Subscript[X, i] (X_i), Subscript[Y, i, i+1] (Y_{i,i+1}).
   Twist exponents: Subscript[\[Alpha], i] (alpha_i); alS[S] = Sum of al over a vertex set.

   Main functions:
     aDec[n]              all 4^(n-1) acyclic decorated graphs
     TubePoly[tube, n]    tube polynomial B_tau
     CutTubings[g]        the set of cut-tubings C_g  (Box acyclicToTubings)
     SgnTubing[csf, g]    sgn_csf                     (eq. sgn + Box tubeOrd)
     Regions[g]           regions R_g                 (Box regions)
     RegionLetters[g]     letters f_r on the cut
     GammaCycle[g]        cycle-basis data: gamma_g = sum_csf sgn delta_csf(Delta_g)
     PhiForm[g]           function basis: phi_g = Omega[CheckGamma_g]
     WW[a], WWb[a]        winding weights W, Wbar
     PhysCoeffRule[g]     coefficient of gamma_g in gamma_phys (general nested-flag rule)
     PhysCoeffClosed[g]   non-recursive ternary-sum form of the same coefficient
     PhysContourExpand[n] gamma_phys = sum_g PhysCoeffRule[g] gamma[g]
*)


(* ::Subsubsection:: *)
(*decorated graphs and tube polynomials:*)


aDec[n_Integer]/;n>=1:=Tuples[{"=",">","<","."},n-1];


(* tube = interval of vertices {i,...,j}, stored as {i,j} *)
TubeVerts[{i_,j_}]:=Range[i,j];
AllTubes[n_Integer]:=Flatten[Table[{i,j},{i,n},{j,i,n}],1];


TubePoly[{i_,j_},n_Integer]:=Sum[x[v]+Subscript[X, v],{v,i,j}]+If[i>1,Subscript[Y, i-1, i-1+1],0]+If[j<n,Subscript[Y, j, j+1],0];


alS[S_List]:=Total[(Subscript[\[Alpha],#]&)/@S];


(* ::Subsubsection::Closed:: *)
(*cut tubings (Box acyclicToTubings):*)


(* a tube tau crosses edge e={v,v+1} if exactly one endpoint is inside *)
TubeCrossesQ[{i_,j_},{v_,w_}]:=Xor[i<=v<=j,i<=w<=j];
TubeEncirclesQ[{i_,j_},{v_,w_}]:=(i<=v<=j)&&(i<=w<=j);


TubeAllowedQ[tube_,g_List]:=Module[{n=Length[g]+1,e,dec},
  And@@Table[
    e={v,v+1};dec=g[[v]];
    Which[
      TubeCrossesQ[tube,e],
        dec==="."||(dec===">"&&tube[[1]]<=v<=tube[[2]])||(dec==="<"&&tube[[1]]<=v+1<=tube[[2]]),
      TubeEncirclesQ[tube,e],
        dec=!=".",
      True,True],
    {v,n-1}]];


NonCrossingQ[{i1_,j1_},{i2_,j2_}]:=Module[{s1=Range[i1,j1],s2=Range[i2,j2]},
  SubsetQ[s1,s2]||SubsetQ[s2,s1]||Intersection[s1,s2]==={}];


CutTubings[g_List]:=CutTubings[g]=Module[{n=Length[g]+1,allowed,maximalQ,colls},
  allowed=Select[AllTubes[n],TubeAllowedQ[#,g]&];
  colls=Select[Subsets[allowed],And@@(NonCrossingQ@@@Subsets[#,{2}])&];
  maximalQ[c_]:=NoneTrue[Complement[allowed,c],
    Function[t,And@@(NonCrossingQ[t,#]&/@c)]];
  Select[colls,maximalQ]];


(* ::Subsubsection::Closed:: *)
(*regions (Box regions) and tube ordering (Box tubeOrd):*)


(* maximal runs of consecutive sites joined by pinched ("=") edges.
   Plain list ops -- avoids Graph/ConnectedComponents, which a loaded legacy
   package (Combinatorica`/GraphUtilities`) may shadow. *)
Regions[g_List]:=Module[{n=Length[g]+1,regs={{1}},i},
  Do[
    If[g[[i]]==="=",
      regs[[-1]]=Append[regs[[-1]],i+1],
      regs=Append[regs,{i+1}]],
    {i,n-1}];
  regs];


(* Box tubeOrd: more vertices first, then more enclosed edges (automatic for
   interval tubes), then lexicographic by minimal non-shared vertex. *)
TubeOrder[tubes_List]:=SortBy[tubes,{-(#[[2]]-#[[1]]+1)&,First}];


(* eq. (sgn): compare the lexicographic region order to the tube order via the
   map <v>_csf = smallest tube containing the region of v *)
SgnTubing[csf_List,g_List]:=Module[{regs=Regions[g],tubeOf,listA,boxed},
  tubeOf[r_]:=First[SortBy[Select[csf,SubsetQ[TubeVerts[#],r]&],#[[2]]-#[[1]]&]];
  listA=tubeOf/@regs;
  boxed=TubeOrder[csf];
  Signature[Flatten[Position[boxed,#]&/@listA]]];


(* ::Subsubsection::Closed:: *)
(*letters and cut geometry:*)


(* On the cut B_csf = 0, each region satisfies Sum_{v in r} x_v = -f_r.
   f_r is found from the unique combination of tube polynomials equal to
   Sum_{v in r} x_v + const. Tubing-independent (draft eq. cutSpace1). *)
RegionLetters[g_List]:=Module[{n=Length[g]+1,csf=First[CutTubings[g]],Bs,xs,mat,target,sol},
  xs=x/@Range[n];
  Bs=TubePoly[#,n]&/@csf;
  mat=Transpose[Table[Coefficient[B,xv],{B,Bs},{xv,xs}]];
  Table[
    target=Table[Boole[MemberQ[r,v]],{v,n}];
    sol=LinearSolve[mat,target];
    r->Simplify[sol . (Bs/.Thread[xs->0])],
    {r,Regions[g]}]];


(* ::Subsubsection::Closed:: *)
(*cycle basis:  gamma_g = delta_{C_g}(Delta_g)   (draft eq. FRWContours_quick)*)


GammaCycle[g_List]:=<|
  "graph"->g,
  "tubings"->CutTubings[g],
  "signs"->(SgnTubing[#,g]&/@CutTubings[g]),
  "degenerate"->Length[CutTubings[g]]>1,
  "regions"->Regions[g],
  "letters"->RegionLetters[g],
  "cycle"->Sum[SgnTubing[csf,g]*deltaC[TubeOrder[csf]],{csf,CutTubings[g]}][Delta[g]]
|>;


(* ::Subsubsection::Closed:: *)
(*function basis:  phi_g = Omega[CheckGamma_g]   (draft eq. Omega[CheckGamma])*)


PhiForm[g_List]:=Module[{n=Length[g]+1,regs=Regions[g],regfactors,tubepart},
  regfactors=Flatten[Table[dlog[x[v]/x[Min[r]]],{r,regs},{v,Rest[r]}]];
  tubepart=Sum[SgnTubing[csf,g]*
      Wedge@@(dlog[TubePoly[#,n]]&/@TubeOrder[csf]),
    {csf,CutTubings[g]}];
  If[regfactors==={},tubepart,Wedge[tubepart,Wedge@@regfactors]]];


(* ::Subsubsection::Closed:: *)
(*winding weights and physical-contour coefficients (derived via Lam):*)


WW[a_]:=-Pi Exp[-I Pi a]/Sin[Pi a];      (* W(a)    = 2 pi i b^2/(b^2-1), b=E^(-i pi a) *)
WWb[a_]:=-Pi Exp[+I Pi a]/Sin[Pi a];     (* Wbar(a) = 2 pi i/(b^2-1); W - Wbar = 2 pi i *)
WV[a_]:=WWb[a]+Pi I;                     (* V(a) = (W+Wbar)/2 = -Pi Cot[Pi a]: two-sided
   (symmetric) winding weight.  Appears at a tube that straddles a sink fed from BOTH
   sides (a branch step in the flag-sum); a one-sided tube keeps W/Wbar. *)

(* rewrite the exponential form 1/(E^(2 pi i s)-1) back into the E/Sin (W) form of the paper,
   1/(E^(2 pi i s)-1) = -i e^(-i pi s) Csc(pi s)/2.  Apply to a Simplify'd coefficient to
   restore -pi e^(-+ i pi a)/sin(pi a) factors. *)
sinForm[expr_]:=expr//.HoldPattern[Power[-1+E^z_,-1]]:>
  With[{s=z/(2 I Pi)},-I E^(-I Pi s) Csc[Pi s]/2];


(* leading order as the twist exponents al -> 0:  Csc[pi a] -> 1/(pi a), Sin[pi a] -> pi a,
   E^(+-i pi al) -> 1, and the simplified denominator (-1 + E^c) -> c.  So W(a),Wbar(a) -> -1/a.
   leadingExpQ: the exponent is a (pi-)multiple of the al's only (no kinematic x). *)
leadingExpQ[c_]:=FreeQ[c,x]&&!FreeQ[c,Pi];   (* exponent is a pi-phase of the twist, no kinematics *)
symbolmodpi[func_]:=Module[{f},
  f=func/.{(-1+E^(c_)):>c/;leadingExpQ[c],(1-E^(c_)):>-c/;leadingExpQ[c]};
  f/.{Csc[xx_]:>1/xx,Sec[xx_]:>1,Sin[xx_]:>xx,Cos[xx_]:>1,Tan[xx_]:>xx,Cot[xx_]:>1/xx,
      E^(c_):>1/;leadingExpQ[c]}];


(* components of g with broken edges removed *)
BrokenComponents[g_List]:=Module[{n=Length[g]+1,cuts},
  cuts=Flatten[Position[g,"."]];
  TubeVerts/@Partition[Join[{1},Flatten[{#,#+1}&/@cuts],{n}],2]];


(* complement rule, evaluated on one tubing csf:
   prod over components K:  W(alpha_K) * prod over tubes tau strictly inside K:
   Wbar(alpha_{parent(tau) minus tau}), parent = smallest enclosing tube or K *)
CoeffFromTubing[csf_List,g_List]:=Module[{comps=BrokenComponents[g],sets,parent},
  sets=TubeVerts/@csf;
  Times@@Table[
    WW[alS[K]]*Times@@Table[
      parent=First[SortBy[Select[Append[sets,K],SubsetQ[#,tau]&&#=!=tau&],Length]];
      WWb[alS[Complement[parent,tau]]],
      {tau,Select[sets,SubsetQ[K,#]&&#=!=K&]}],
    {K,comps}]];


(* Historical complement-rule experiment, retained for comparisons only.  It is
   not the physical coefficient for general graphs; use PhysCoeffRule/PhysCoeff. *)
PhysCoeffComplementExperiment[g_List]:=Module[{cands},
  cands=DeleteDuplicates[Simplify[CoeffFromTubing[#,g]&/@CutTubings[g]]];
  If[Length[cands]==1,First[cands],AmbiguousCoeff@@cands]];


(* ============================ contour coefficient c_g ============================
   Three versions were developed.  v1 and v2.2 are SUPERSEDED, kept commented below for
   reference; the ACTIVE definition is v3 (after the commented blocks).  Function names are
   reused -- only v3 is uncommented, so it is the live PhysCoeffRule.
     v1   : nested-flag + single-sink V-branch flag-sum (physFlagCoeff / physOrientedCoeff).
     v2.1 : (user) sum over ALL tubings, W per tube, (2 Pi i)^(n-#tubes)   [not coded here].
     v2.2 : (user) reverse arrows + sum over edge-crossing tubings (construction2).
     v3   : (user, ACTIVE) recursive soft-condition solver.
   v1 and v2.2 are correct through subleading but wrong at subsubleading for the single
   interior-sink 4-chains ><< / >><; v3 fixes this by construction (exact soft identity). *)

(* ---- v1 (SUPERSEDED): flag-sum -----------------------------------------------------------
physOrientedCoeff[super_List,ori_List,aK_]:=Module[
    {m=Length[super],factors={},i=1,tubeL,tubeR,merged,cm,cL,cR,tube,comp},
  If[m==1,Return[WW[aK]]];
  While[i<=m-1,
    If[ori[[i]]==">"&&i<m-1&&ori[[i+1]]=="<",
      tubeL=Flatten[super[[1;;i]]]; tubeR=Flatten[super[[i+2;;m]]];
      merged=Join[tubeL,tubeR]; cm=aK-alS[merged]; cL=aK-alS[tubeL]; cR=aK-alS[tubeR];
      AppendTo[factors,WWb[cm](2 Pi I+WWb[cL]+WWb[cR])]; i+=2,
      tube=If[ori[[i]]==">",Flatten[super[[1;;i]]],Flatten[super[[i+1;;m]]]];
      comp=aK-alS[tube]; AppendTo[factors,WWb[comp]]; i+=1]];
  WW[aK]*Times@@factors];
countSinks[ori_List,m_Integer]:=Length[Select[Range[m],(#==1||ori[[#-1]]==">")&&(#==m||ori[[#]]=="<")&]];
physFlagCoeff[super_List,ori_List,aK_]:=Module[{m=Length[super],sink,grow,alphaT},
  If[m==1,Return[WW[aK]]];
  alphaT[{a_,b_}]:=alS[Flatten[super[[a;;b]]]];
  sink=First[Select[Range[m],(#==1||ori[[#-1]]==">")&&(#==m||ori[[#]]=="<")&]];
  grow[{a_,b_}]:=grow[{a,b}]=Module[{opts={},br},
    If[a>1&&ori[[a-1]]==">",AppendTo[opts,{a-1,b}]];
    If[b<m&&ori[[b]]=="<",AppendTo[opts,{a,b+1}]];
    br=Length[opts]>=2;
    Total[Function[o,If[o=={1,m},WW[aK],(If[br,WV,WWb][alphaT[o]]) grow[o]]]/@opts]];
  WWb[alphaT[{sink,sink}]] grow[{sink,sink}]];
  v1 routing:  physComponentCoeff -> If[countSinks[ori,Length[super]]==1, physFlagCoeff, physOrientedCoeff]
---- end v1 ---- *)

(* ---- v2.2 (SUPERSEDED): reverse-arrow tube sum (construction2) ---------------------------
construction2[super_List, ori_List, aK_] := Module[
    {m=Length[super], alphaT, tubes, proper, crosses, compatQ, edges, subs},
  If[m==1, Return[WW[aK]]];
  alphaT[{i_,j_}] := alS[Flatten[super[[i;;j]]]];
  tubes = Select[Flatten[Table[{i,j},{i,m},{j,i,m}],1],
     ((#[[1]]==1 || ori[[#[[1]]-1]]==">") && (#[[2]]==m || ori[[#[[2]]]]=="<")) &];
  proper = DeleteCases[tubes, {1,m}];
  crosses[{i_,j_}, k_] := (k==i-1 || k==j);
  compatQ[{i_,j_},{k_,l_}] := Or[i<=k && l<=j, k<=i && j<=l, j<k-1, l<i-1];
  edges = Range[m-1];
  subs = Select[Subsets[proper],
     (And @@ (compatQ @@ # & /@ Subsets[#, {2}])) &&
      (And @@ Table[AnyTrue[#, Function[tb, crosses[tb, k]]], {k, edges}]) &];
  Sum[(2 Pi I)^(m - 1 - Length[s]) WW[aK] (Times @@ (WWb[alphaT[#]] & /@ s)), {s, subs}]];
  v2.2 routing:  physComponentCoeff -> construction2;  PhysCoeffRule = Times@@ over broken comps
---- end v2.2 ---- *)

(* ---- v3 (ACTIVE): recursive soft-condition solver ----------------------------------------
   Base case -- a graph with NO "<" edge ("all-right": every arrow ">", plus "=" pinches and "."
   breaks) is the trusted conjecture: broken "." factorizes, "=" pinches merge into super-sites,
   and each all-> component is the nested product W(alpha_comp) Prod_{k>=2} Wbar(alpha_suffix_k).
   Recursion -- pick the first "<" edge i and apply the soft identity (any single edge, the
   others arbitrary)  2 Pi I c(=) + c(>) + c(<) - c(.) = 0, i.e.
       c(...<...) = c(...,.,...) - c(...,>,...) - 2 Pi I c(...,=,...),
   each RHS graph having one fewer "<"; terminates at the all-right base. *)
baseRightComp[verts_List, g_List] := Module[{a=Min[verts], b=Max[verts], edges, super, m, aK},
  edges = If[b>a, g[[a;;b-1]], {}];
  super = {{a}};
  Do[If[edges[[j]]==="=", super[[-1]]=Append[super[[-1]], a+j], AppendTo[super, {a+j}]],
    {j, Length[edges]}];
  m = Length[super]; aK = alS[verts];
  WW[aK] Product[WWb[alS[Flatten[super[[k;;m]]]]], {k, 2, m}]];

baseRight[g_List] := Module[{n=Length[g]+1, cuts, comps},
  cuts = Flatten[Position[g, "."]];
  comps = Range @@@ Partition[Join[{1}, Flatten[{#,#+1}&/@cuts], {n}], 2];
  Times @@ (baseRightComp[#, g] & /@ comps)];

PhysCoeffRule[g_List] := PhysCoeffRule[g] = If[FreeQ[g, "<"], baseRight[g],
  With[{i = First @ FirstPosition[g, "<"]},
    PhysCoeffRule[ReplacePart[g, i -> "."]]
     - PhysCoeffRule[ReplacePart[g, i -> ">"]]
     - 2 Pi I PhysCoeffRule[ReplacePart[g, i -> "="]]]];

(* Backward-compatible public name.  The pre-v3 definition above is retained only
   as the historical complement-rule experiment; all callers should receive the
   active nested-tail plus soft-recursion coefficient. *)
PhysCoeff[g_List] := PhysCoeffRule[g];

(* Explicit, order-independent form of the soft recursion.  Every left edge is
   independently replaced by ., >, or =, with weights 1, -1, and -2 Pi I.
   Each resulting graph is all-right and is evaluated by baseRight. *)
PhysCoeffClosed[g_List]:=Module[{left=Flatten@Position[g,"<"]},
  Total[Table[
    With[{h=ReplacePart[g,Thread[left->r]]},
      (-1)^Count[r,">"]*(-2 Pi I)^Count[r,"="]*baseRight[h]],
    {r,Tuples[{".",">","="},Length[left]]}]]];


(* ::Subsubsection:: *)
(*the two bases, indexed by decorated graphs aDec[n]:*)


(* contour (cycle) basis: gamma_g = delta_{C_g}(Delta_g).
   Each record carries the cut tubings + signs (which residues, draft FRWContours_quick)
   and the bounded chamber Delta_g (region simplices Sum_{v in r} x_v = -f_r). *)
ContourBasis[n_Integer]:=Association[#->GammaCycle[#]&/@aDec[n]];


(* integrand (cocycle) basis: phi_g = Omega[CheckGamma_g], the dlog forms. *)
IntegrandBasis[n_Integer]:=Association[#->PhiForm[#]&/@aDec[n]];


(* expand the physical CONTOUR (positive orthant) into the cycle basis, abstractly:
   gamma_phys = Sum_g c_g gamma[g], c_g = PhysCoeffRule[g] (the general nested-flag + sink
   rule, all-order in alpha; no (-1)^#oriented sign). *)
PhysContourExpand[n_Integer]:=Sum[PhysCoeffRule[g]*gamma[g],{g,aDec[n]}];

(* pinchGammaRatio[g]: the Gamma-prefactor of the cycle g, taken on EACH maximal run of pinched
   "=" edges (a merged super-site/block) only.  For a block B of sites the factor is
   Prod_{v in B} Gamma(1+alpha_v) / Gamma(1+Sum_{v in B} alpha_v); a singleton block (any non-"="
   neighbour) gives 1, so unpinched graphs carry no prefactor. *)
pinchGammaRatio[g_List]:=Module[{blocks={{1}}},
  Do[If[g[[j]]==="=",blocks[[-1]]=Append[blocks[[-1]],j+1],AppendTo[blocks,{j+1}]],
    {j,Length[g]}];
  Times@@((Product[Gamma[1+Subscript[\[Alpha],v]],{v,#}]/
           Gamma[1+Sum[Subscript[\[Alpha],v],{v,#}]])&/@blocks)];

(* same expansion, with the per-pinched-block Gamma-prefactor pulled out:
   gamma[g] -> pinchGammaRatio[g] * gammazetafree[g] (the same prefactor CloseChainIH carries
   over CloseChainIHzetafree).  Pair gammazetafree[g] with the zeta-free region functions. *)
PhysContourExpandnet[n_Integer]:=PhysContourExpand[n]/.gamma[g_]:>pinchGammaRatio[g]*gammazetafree[g];


(* expand the physical INTEGRAND into the cocycle basis, abstractly:
   phi_phys = Sum_h d_h phi[h], keeping phi[{...}] as abstract heads.
   This is draft eq. (2.85) (eq:partialFractionedPsi) applied directly: the sum is over
   the NO-PINCH decorated graphs g (decorations {<,>,.}), with coefficient (-1)^(#broken
   edges of g).  Works at all n; coefficients are exactly +-1. *)
PhysIntegrandExpand[n_Integer]:=Sum[(-1)^Count[g,"."]*phi[g],{g,Select[aDec[n],FreeQ[#,"="]&]}];


(* compact human-readable summary of contour g: the signed residues and the chamber *)
ContourSummary[g_List]:=Module[{gc=GammaCycle[g]},
  <|"graph"->g,
    "residues"->Thread[gc["signs"]->(TubeOrder/@gc["tubings"])],
    "chamber Delta_g (region: Sum x = -letter)"->
       (Sum[x[v],{v,#[[1]]}]->-#[[2]]&/@gc["letters"]),
    "degenerate"->gc["degenerate"]|>];


(* ::Subsubsection:: *)
(*the 2->1 period map:  (gamma_g, phi_h)  |->  P_{gh} = <gamma_g | phi_h> as an integral*)


(* phi_g as a list of terms {sgn_csf, {f_1,...,f_n}} where the f_i are the (ordered)
   dlog arguments: tube polynomials of csf, then region forms x_v/x_min.  This mirrors
   PhiForm[g] but avoids Wedge's auto-simplification. *)
PhiFormList[g_List]:=Module[{n=Length[g]+1,regs=Regions[g]},
  Table[{SgnTubing[csf,g],
    Join[TubePoly[#,n]&/@TubeOrder[csf],
         Flatten[Table[x[v]/x[Min[r]],{r,regs},{v,Rest[Sort[r]]}]]]},
    {csf,CutTubings[g]}]];


(* rational coefficient of the dlog top-form:  phi = FormRational[h] * dx_1/\.../\dx_n.
   dlog f_1 /\ ... /\ dlog f_n = Det[ d(log f_i)/dx_j ] dx^n. *)
FormRational[h_List]:=Module[{n=Length[h]+1,vars=x/@Range[Length[h]+1]},
  Total[#[[1]]*Det[Outer[D[Log[#1],#2]&,#[[2]],vars]]&/@PhiFormList[h]]];


(* per-region cut data for contour g: which variable is eliminated, the chamber, etc.
   The cut sets, per region r, the rearranged on-shell condition  Sum_{v in r} x_v = -f_r
   (draft eq. partialRegion); we eliminate x_{min r}.  Regions have disjoint vertices,
   so this multi-residue and the chamber Delta_g = Prod_r Delta_r both factorize. *)
CutData[g_List]:=Module[{lets=RegionLetters[g]},
  Table[Module[{r=reg,rbar=Min[reg],fr=(reg/.lets),free},
    free=Rest[Sort[reg]];
    <|"region"->Sort[reg],"min"->rbar,"free"->free,"letter"->fr,
      "hyperplane"->(Sum[x[v],{v,reg}]+fr),
      "elim"->(x[rbar]->-fr-Sum[x[v],{v,free}]),
      "domain"->Join[(x[#]<=0)&/@free,{Sum[x[v],{v,free}]>=-fr}]|>],
    {reg,Regions[g]}]];


(* PeriodData[g,h]: full record of the integral P_{gh}.
   Res_{C_g} acts on the tubes of g (= region hyperplanes), stripping those |R_g| poles
   from FormRational[h] and eliminating x_{min r}; what remains is integrated, with the
   twist u_G, over Delta_g.  ndim = n - |R_g| integration variables. *)
(* sequential residue of a rational top-form coefficient R along the cut tubes (eliminating
   one variable per tube): cancel each simple pole before substituting, so non-poles give 0
   and non-transverse 0/0 (when a phi_h pole also vanishes on the cut) resolves correctly.
   Tubes processed smallest-first so each root is explicit; sign tracked to the dx-ordering. *)
SeqResidue[R_,tubeList_,n_]:=Module[{cur=R,tubes=SortBy[tubeList,{#[[2]]-#[[1]]&,First}],Bsub,order={},v,root,perm},
  Bsub=TubePoly[#,n]&/@tubes;
  Do[
    v=SelectFirst[x/@Range[n],!FreeQ[Bsub[[i]],#]&&FreeQ[order,#]&];
    root=v/.First@Solve[Bsub[[i]]==0,v];
    cur=Cancel[(v-root)*cur]/.v->root;                  (* residue at simple pole v=root; 0 if regular *)
    Bsub=Bsub/.v->root;
    AppendTo[order,v],
    {i,Length[tubes]}];
  (* sign relating elimination order to ascending dx-order *)
  perm=Signature[order]*Signature[Sort[order]];
  perm*cur];

PeriodData[g_List,h_List]:=Module[{n=Length[g]+1,cd=CutData[g],elim,elimVars,Rh,Rcut,ucut,freeAll,intd},
  elim=#["elim"]&/@cd;                                   (* region elimination x_rbar = -f_r-... *)
  elimVars=x[#["min"]]&/@cd;
  Rh=FormRational[h];
  (* multi-residue along the cut tubes, summed over tubings with signs *)
  Rcut=Simplify@Total[SgnTubing[#,g]*SeqResidue[Rh,TubeOrder[#],n]&/@CutTubings[g]];
  ucut=PhysTwist[n]/.elim;                               (* twist on the cut (tubing-independent) *)
  freeAll=Flatten[#["free"]&/@cd];
  intd=ucut*Rcut;
  <|"g"->g,"h"->h,"ndim"->Length[freeAll],"freeVars"->(x/@freeAll),
    "eliminated"->elimVars,"cut"->elim,
    "twist"->ucut,"formCut"->Rcut,"integrand"->intd,
    "domain"->Flatten[#["domain"]&/@cd],"regions"->cd,
    "vanishes"->(Simplify[Rcut]===0)|>];


(* single integral form: P_{gh} = Inactive Integrate of u_G * Res_{C_g}[phi_h] over Delta_g *)
PeriodIntegral[g_List,h_List]:=Module[{pd=PeriodData[g,h]},
  If[pd["ndim"]==0,
    HoldForm[P][g,h]==pd["integrand"],          (* fully localized: residue value, no integral *)
    HoldForm[P][g,h]==Inactive[Integrate][pd["integrand"],
      Evaluate[Sequence@@({#,Element->pd["domain"]}&/@pd["freeVars"])]]]];


(* just the unintegrated integral (the RHS of PeriodIntegral); 0 when the period vanishes *)
PeriodForm[g_List,h_List]:=If[PeriodData[g,h]["vanishes"],0,Last[PeriodIntegral[g,h]]];


(* combine abstract gamma[g] and phi[h] into the unintegrated integral form: every product
   gamma[g] phi[h] -> <gamma_g|phi_h> as an Inactive integral.  Apply to the product of the
   contour and integrand expansions to get the wavefunction as a sum of unevaluated integrals. *)
CombineToIntegral[expr_]:=Expand[expr]/.gamma[g_] phi[h_]:>PeriodForm[g,h];


(* the physical wavefunction psi = <gamma_phys|phi_phys> as a sum of unintegrated integrals:
   psi = Sum_{g,h} c_g d_h <gamma_g|phi_h>, with c_g = Lam coeffs, d_h = +-1 (eq. 2.85). *)
PhysWavefunctionExpand[n_Integer]:=CombineToIntegral[PhysContourExpand[n]*PhysIntegrandExpand[n]];


(* assign each irreducible factor of the integrand to a region (by which region's free
   vars it contains); factors with no free x-vars become an overall prefactor; factors
   spanning >=2 regions are "couplings" (factorization fails). *)
PeriodFactorize[g_List,h_List]:=Module[{pd=PeriodData[g,h],facs,freeOf,regOf,prefac,perReg,coup},
  facs=FactorList[Together[pd["integrand"]]];        (* {{poly,exp},...} *)
  freeOf=#["free"]&/@pd["regions"];
  (* find x[i] even inside symbolic powers like x[i]^Subscript[\[Alpha], i] (Variables would hide it) *)
  regOf[p_]:=Module[{vs=DeleteDuplicates[Cases[p,x[i_]:>i,{0,Infinity}]],in},
    If[vs==={},Return[0]];                            (* external-only -> prefactor *)
    in=Select[Range[Length[freeOf]],Complement[vs,freeOf[[#]]]==={}&];
    If[in==={},-1,First[in]]];                        (* -1: spans multiple regions *)
  prefac=Times@@(#[[1]]^#[[2]]&/@Select[facs,regOf[#[[1]]]===0&]);
  coup=Times@@(#[[1]]^#[[2]]&/@Select[facs,regOf[#[[1]]]===-1&]);
  perReg=Table[Times@@(#[[1]]^#[[2]]&/@Select[facs,regOf[#[[1]]]===k&]),{k,Length[pd["regions"]]}];
  <|"prefactor"->prefac,"coupling"->coup,"perRegion"->perReg,"data"->pd,
    "factorizes"->(coup===1)|>];


(* factorized form: P_{gh} = prefactor * Prod_r ( Inactive Integral over Delta_r ).
   Region factors with no free variable are localized residues (the integral collapses to
   evaluating the integrand at the cut point). *)
PeriodProduct[g_List,h_List]:=Module[{f=PeriodFactorize[g,h],pd,assign},
  pd=f["data"];
  assign=Table[Module[{reg=pd["regions"][[k]],fv,piece},
      fv=x/@reg["free"];piece=f["perRegion"][[k]];
      If[fv==={},piece,
        Inactive[Integrate][piece,Evaluate[Sequence@@({#,Element->reg["domain"]}&/@fv)]]]],
    {k,Length[pd["regions"]]}];
  HoldForm[P][g,h]==(f["prefactor"]*
    If[f["coupling"]===1,1,HoldForm[CouplingIntegral][f["coupling"]]]*Times@@assign)];


(* ::Subsubsection:: *)
(*representing each region integral by CloseChainSymbol1less (user's notebook):*)


(* CloseChainIH[chainlist, alphalist, w]: the chain function (Goncharov polylog, in IH).
   chainlist = {X1, Y12, X2, ..., Xm} (odd = site energies, even = edge energies);
   alphalist = {alpha_1, ..., alpha_m}, one per site;  w = the EXTRA raised weight.
   Multi-site (chain length 2L-1 > 1): twist every partial-fraction term of CloseChainIHrule
   by TwistedCloseIHsingle, carrying that term's ordered alphalist and w, sum, and multiply by
   the Gamma-prefactor  Prod_alpha Gamma(1+alpha) / Gamma(1+Total[alphalist])  (the GammaGamma/
   Gamma leading-singularity normalization; it equals 1 for a single site).
   Single site {x}: alpha^w IH[0,...,0,-x] with w+1 leading zeros. *)
CloseChainIH[chainlist_List, alphalist_, w_Integer] /;
   Length[chainlist] == 2 Length[alphalist] - 1 > 1 :=
  Product[Gamma[1 + alpha], {alpha, alphalist}]/Gamma[1 + Total[alphalist]]*
   (TwistedCloseIHsingle[##, w] & @@ # & /@
      CloseChainIHrule[chainlist, alphalist] // Total);

CloseChainIH[{x_}, {alpha_}, w_Integer] :=
 alpha^w IH @@ Append[Table[0, w + 1], -x]

(* CloseChainIHzetafree[chainlist, alphalist, w]: identical to CloseChainIH but WITHOUT the
   Gamma-prefactor Prod_alpha Gamma(1+alpha)/Gamma(1+Total[alphalist]).  For a single site the
   prefactor is 1, so the two agree there. *)
CloseChainIHzetafree[chainlist_List, alphalist_, w_Integer] /;
   Length[chainlist] == 2 Length[alphalist] - 1 > 1 :=
  (TwistedCloseIHsingle[##, w] & @@ # & /@
     CloseChainIHrule[chainlist, alphalist] // Total);

CloseChainIHzetafree[{x_}, {alpha_}, w_Integer] :=
 alpha^w IH @@ Append[Table[0, w + 1], -x]


(* CloseChainIHrule[chainlist, alphalist]: the same w=0 partial-fraction decomposition, but
   instead of SUMMING the terms it returns each one tagged with its ordered alphalist.
   Each permutation sigma of the m sites is one partial fraction: the nested-subset IH term
   IH[0, -E_{S1}, ..., -E_{S_{m-1}}, -X_T] (S_k = first k sites of sigma) together with the
   alphas reordered to that nesting, alphalist[[sigma]].  Output: a list of {IH-term, alphas}
   pairs.  Self-contained -- does NOT call CloseChainIH (which will be rewritten). *)
CloseChainIHrule[chainlist_List,alphalist_]/;Length[chainlist]==2 Length[alphalist]-1:=Module[{xs,ys,m,XT,en},
  xs=chainlist[[1;;;;2]];
  ys=chainlist[[2;;;;2]];
  m=Length[xs]; XT=Total[xs];
  en[S_]:=Total[xs[[S]]]+Sum[If[Xor[MemberQ[S,k],MemberQ[S,k+1]],ys[[k]],0],{k,m-1}];
  Table[
    {IH@@Join[{0},Table[-en[Take[sigma,k]],{k,m-1}],{-XT}],   (* the IH function term *)
     alphalist[[sigma]]},                                      (* the alphas in sigma's order *)
    {sigma,Permutations[Range[m]]}]];


(* CloseChainSymbol1less[xychain] takes one alternating chain {X_i,Y_{i,i+1},...,X_j}.
   For a region r={i,...,j} of contour g, the chain is the region's energies, with the
   two endpoint X's shifted by the boundary Y's so the chain total energy = the region
   letter f_r.  Internal Y's are Subscript[Y, i..j-1, i..j-1+1].  Subscript[X, i]=X_i, Subscript[Y, i, i+1]=Y_{i,i+1}. *)
RegionChain[g_List,r_List]:=Module[{n=Length[g]+1,i=Min[r],j=Max[r],fr,bdry,xs,ys},
  fr=Sort[r]/.RegionLetters[g];
  bdry=Simplify[fr-Sum[Subscript[X, v],{v,i,j}]];                  (* the +-Y boundary terms *)
  xs=Table[Subscript[X, v],{v,i,j}];
  If[i>1,xs[[1]]+=Coefficient[bdry,Subscript[Y, i-1, i-1+1]]*Subscript[Y, i-1, i-1+1]];     (* left endpoint shift *)
  If[j<n,xs[[-1]]+=Coefficient[bdry,Subscript[Y, j, j+1]]*Subscript[Y, j, j+1]];        (* right endpoint shift *)
  ys=Table[Subscript[Y, v, v+1],{v,i,j-1}];
  Riffle[xs,ys]];


(* NOTE (2026-07-28): the CiTi shuffle machinery (shufWords, shuf2, CiTiShuffle,
   ShuffleProduct) moved to symbology.m -- it is generic symbol algebra, not cosmology. *)


(* ungraded version: the shuffle product of one CloseChain[chain_r] per region (no weight
   second argument, no al prefactor). *)
ContourChainInt[g_List]:=ShuffleProduct@@(Function[r,CloseChain[RegionChain[g,r],Subscript[\[Alpha],#]&/@r,0]]/@Regions[g]);


(* weight grading with the constraint  Sum_i (w_i - 1) + n = w, where n = total number of
   X variables (= number of vertices), and each w_i >= 0.  Equivalently Sum_i w_i = w-n+k
   with k = number of regions.  Each region symbol is now CloseChain[chain, alphaset, w_i]
   (alphaset = the region's vertex set, w_i = extra raised weight); they are combined by
   the shuffle.  (The old scalar Subscript[\[Alpha], region]^(w_i) prefactor is absorbed into CloseChain.) *)
ContourChainInt[g_List,w_Integer]:=Module[{regs=Regions[g],n=Length[g]+1,k,chains,S,wdists},
  k=Length[regs];
  chains=RegionChain[g,#]&/@regs;
  S=w-n+k;                                                  (* = Sum_i w_i, w_i >= 0 *)
  If[S<0,Return[0]];
  wdists=Select[Tuples[Range[0,S],{k}],Total[#]==S&];
  Sum[
    (* alpha-set (region) and extra weight d[[i]] now live INSIDE CloseChain; no al^d prefactor *)
    ShuffleProduct@@Table[CloseChain[chains[[i]],Subscript[\[Alpha],#]&/@regs[[i]],d[[i]]],{i,k}],
    {d,wdists}]];


(* Fixed-prefix periods.  The new functions leave the old permutation-based
   interfaces unchanged.  Each internal Y has the common +i epsilon prescription;
   a signed Y in a prefix inherits that sign, without a separate branch flip.
   CloseChainIHrulenew returns {signed IH word, ordered alphas} pairs.
   The third argument of CloseChainIH[zetafree]new is EXTRA weight, as above.
   A singleton is a localized power: its extra-weight-zero term is exactly 1. *)
CloseChainIHrulenew[chainlist_List, alphalist_List] /; Length[chainlist] == 2 Length[alphalist] - 1 && Length[alphalist] > 1 := Module[{xs = chainlist[[1 ;; ;; 2]], ys = chainlist[[2 ;; ;; 2]], m = Length[alphalist]}, Table[{(Times @@ signs) (IH @@ Join[{0}, Table[-Total[xs[[1 ;; j]]] - signs[[j]] ys[[j]], {j, m - 1}], {-Total[xs]}]), alphalist}, {signs, Tuples[{1, -1}, m - 1]}]];

CloseChainIHzetafreenew[chainlist_List, alphalist_List, w_Integer] /; Length[chainlist] == 2 Length[alphalist] - 1 && Length[alphalist] > 1 && w >= 0 := Total[(#[[1]] /. h_IH :> TwistedCloseIHsingle[h, #[[2]], w]) & /@ CloseChainIHrulenew[chainlist, alphalist]];
CloseChainIHzetafreenew[{xx_}, {aa_}, w_Integer] /; w >= 0 := aa^w Log[-xx]^w/Factorial[w];

CloseChainIHnew[chainlist_List, alphalist_List, w_Integer] /; Length[chainlist] == 2 Length[alphalist] - 1 && Length[alphalist] >= 1 && w >= 0 := (Times @@ (Gamma[1 + #] & /@ alphalist))/Gamma[1 + Total[alphalist]] CloseChainIHzetafreenew[chainlist, alphalist, w];

(* ContourChainIntnew[g,w] is c_g [gamma_g | phi_phys> at TOTAL weight w,
   INCLUDING the contour coefficient and every Gamma/pi/zeta correction.
   It uses ordinary products, not a symbol shuffle.  Do not multiply by c_g again.
   Optional explicit exponents: ContourChainIntnew[g, alphalist, w].
   Weight w means the coefficient of epsilon^(w-n) under alpha_i -> epsilon alpha_i.
   With k regions the pole order is at most k and the minimum weight is n-k.
   The Gamma logarithm below avoids spurious EulerGamma terms in Series. *)
ContourChainIntnew[g_List, w_Integer] /; w >= 0 := ContourChainIntnew[g, Table[Subscript[\[Alpha], i], {i, Length[g] + 1}], w];
ContourChainIntnew[g_List, alphalist_List, w_Integer] /; Length[alphalist] == Length[g] + 1 && w >= 0 && AllTrue[g, MemberQ[{"=", ">", "<", "."}, #] &] := Module[{n = Length[g] + 1, regs = Regions[g], k, s, ee, coeff, factors, result, regionAlphas}, k = Length[regs]; s = w - n + k; If[s < 0, Return[0]]; coeff = PhysCoeffRule[g] /. Subscript[\[Alpha], i_Integer] :> ee alphalist[[i]]; result = Normal@Series[ee^k coeff, {ee, 0, s}]; Do[regionAlphas = alphalist[[reg]]; factors = Normal@Series[Exp[Sum[(-1)^j Zeta[j] (Total[regionAlphas^j] - Total[regionAlphas]^j) ee^j/j, {j, 2, s}]], {ee, 0, s}]; result = Normal@Series[result factors, {ee, 0, s}]; factors = Sum[ee^d CloseChainIHzetafreenew[RegionChain[g, reg], regionAlphas, d], {d, 0, s}]; result = Normal@Series[result factors, {ee, 0, s}], {reg, regs}]; Expand[(-1)^Count[g, "."] Coefficient[result, ee, s]]];


(* GAMMA PREFACTOR (function-level completion).  The symbol-reconstructed chain function
   CloseChainIH[chain,w] gives the PURE (canonical, zeta-free) part correctly, but the true
   wavefunction coefficient is that pure tower times a Beta/leading-singularity normalization
   -- a ratio of Gamma's of the twist exponents -- whose log is a series of zeta-values times
   power sums of the alpha's.  Its symbol is trivial, so the symbol matches while the function
   differs by (zeta values) x (lower-weight CloseChainIH). See Section 7 of
   6. notes by ai/zonotope-expansion-proof/head-site-reduction.pdf.

   For one region (vertex set V):  T_V = Prod_{v in V} Gamma(1+Subscript[\[Alpha], v]) / Gamma(1+ Sum_v Subscript[\[Alpha], v]).
   Single-vertex region -> 1 (no correction).  log T_V = Sum_{k>=2} (-1)^k zeta_k/k
   [ Sum_v Subscript[\[Alpha], v]^k - (Sum_v Subscript[\[Alpha], v])^k ]  (the gamma_E/k=1 term cancels). *)
GammaPrefactor[verts_List]:=Module[{a=(Subscript[\[Alpha],#]&)/@verts},
  Times@@(Gamma[1+#]&/@a)/Gamma[1+Total[a]]];

(* the contour's full prefactor = product over its cut regions *)
PhysGammaPrefactor[g_List]:=Times@@(GammaPrefactor[#]&/@Regions[g]);

(* the prefactor as an alpha->alpha*eps series to order wmax (coefficients = zeta-values x
   polynomials in the al's; T_0=1, T_1=0, T_2 = -zeta_2 Sum_{i<j} al_i al_j, ...) *)
GammaPrefactorSeries[verts_List,wmax_Integer]:=
  Normal@Series[GammaPrefactor[verts]/.Subscript[\[Alpha], v_]:>Subscript[\[Alpha], v] eps,{eps,0,wmax}];


(* like PeriodProduct, but each nontrivial region factor is rendered as an inactive
   CloseChainSymbol1less of that region's chain instead of an explicit Integrate. *)
PeriodChainProduct[g_List,h_List]:=Module[{f=PeriodFactorize[g,h],pd,assign},
  pd=f["data"];
  assign=Table[Module[{reg=pd["regions"][[k]]},
      If[reg["free"]==={},f["perRegion"][[k]],          (* singleton region: localized *)
        Inactive[CloseChainSymbol1less][RegionChain[g,reg["region"]]]]],
    {k,Length[pd["regions"]]}];
  HoldForm[P][g,h]==(f["prefactor"]*
    If[f["coupling"]===1,1,HoldForm[CouplingIntegral][f["coupling"]]]*Times@@assign)];


(* ::Subsubsection:: *)
(*physical FRW integral: integration region and integrand (draft eq. complement_space_two_site):*)


(* the physical wavefunction is over the positive orthant with twist u_G = Prod x_v^al_v,
   times the flat-space wavefunction psi_G (the canonical form of the cosmological
   polytope, Arkani-Hamed-Benincasa-Postnikov arXiv:1709.02813).  For the n-site chain the
   connected tubes are all intervals [i,j]; their polynomials B_tau go in the denominator,
   but psi_G is NOT 1/Prod B_tau -- it carries a nontrivial "adjoint" numerator for n>=3. *)


PhysTubes[n_Integer]:=AllTubes[n];                          (* connected subgraphs of the chain *)


PhysTwist[n_Integer]:=Product[x[v]^Subscript[\[Alpha], v],{v,n}];            (* u_G *)


PhysDenominator[n_Integer]:=Times@@(TubePoly[#,n]&/@PhysTubes[n]);  (* Prod_tau B_tau *)


(* MAXIMAL TUBINGS of the n-chain = the binary bracketings of (1...n) (ABP's recursive
   splitting into two connected subgraphs, eq. (2.44)).  Each is a complete nest: the n
   singleton tubes {i}, the full tube {1,n}, and the n-2 interior tubes of one bracketing
   -- 2n-1 tubes total.  There are Catalan(n-1) of them (n=2:1, n=3:2, n=4:5). *)
MaxTubings[1]:={{{1,1}}};
MaxTubings[n_Integer]:=chainBrackets[1,n];
chainBrackets[i_,i_]:={{{i,i}}};
chainBrackets[i_,j_]:=Module[{res={}},
  Do[Do[Do[AppendTo[res,Join[{{i,j}},L,R]],
     {R,chainBrackets[k+1,j]}],{L,chainBrackets[i,k]}],{k,i,j-1}];res];


(* PARTIAL-FRACTIONED wavefunction (draft eq. (2.85)): sum over the no-pinch decorated
   graphs g (edges >,<,.) of (-1)^#broken phi_g, each phi_g = 1/Prod_{tau in flag(g)} B_tau.
   3^(n-1) terms.  Equals the cosmological-polytope wavefunction times Prod_e(2 y_e). *)
PhysWavefunction[n_Integer]:=Sum[(-1)^Count[g,"."]*FormRational[g],
  {g,Select[aDec[n],FreeQ[#,"="]&]}];


(* the SAME rational in the COMPACT maximal-tubing form: one term per binary bracketing
   (Catalan(n-1) terms: 1,2,5,14,...), each (Prod_e 2 y_e)/(Prod_{tau in T} B_tau).  Two
   terms at 3-site (ABP arXiv:1709.02813, eq. (2.44)): Y's in the numerator, fewer terms. *)
PhysTubingTerm[T_List,n_Integer]:=Product[2 Subscript[Y, e, e+1],{e,n-1}]/Product[TubePoly[t,n],{t,T}];
PhysWavefunctionMaxTubings[n_Integer]:=Sum[PhysTubingTerm[T,n],{T,MaxTubings[n]}];


(* physical integrand u_G * wavefunction (no d^n x measure), in both representations *)
PhysIntegrand[n_Integer]:=PhysTwist[n]*PhysWavefunction[n];
PhysIntegrandMaxTubings[n_Integer]:=PhysTwist[n]*PhysWavefunctionMaxTubings[n];


(* differential form: u_G * wavefunction * dx[1] /\ ... /\ dx[n] *)
PhysForm[n_Integer]:=PhysTwist[n]*PhysWavefunction[n]*(Wedge@@(dx/@Range[n]));


(* integration region: positive orthant, as Integrate-style iterators {x_i,0,Infinity} *)
PhysRegion[n_Integer]:=Table[{x[v],0,Infinity},{v,n}];


(* the wavefunction integral, held unevaluated (use Activate to evaluate) *)
PhysIntegral[n_Integer]:=Inactive[Integrate][PhysIntegrand[n],Sequence@@PhysRegion[n]];


(* numeric evaluation at given exponents/kinematics; rules like
   {Subscript[\[Alpha], 1]->3/10, Subscript[X, 1]->2, Subscript[Y, 1, 1+1]->1, ...}.  Returns a number via NIntegrate. *)
PhysIntegralN[n_Integer,rules_List,opts___]:=NIntegrate[
  Evaluate[PhysIntegrand[n]/.rules],
  Evaluate[Sequence@@(PhysRegion[n]/.rules)],opts];


(* ::Subsubsection:: *)
(*checks / demo (run on load with FRWBasisTests[]):*)


FRWBasisTests[]:=Module[{g2,c2,target,lrr,lrs,g4},
  (* 2-site coefficients vs draft eq. (2.72) *)
  g2={{"="},{">"},{"<"},{"."}};
  c2=Simplify[PhysCoeff/@g2];
  target={-Pi Exp[-I Pi(Subscript[\[Alpha], 1]+Subscript[\[Alpha], 2])]/Sin[Pi(Subscript[\[Alpha], 1]+Subscript[\[Alpha], 2])],
          Pi^2 Exp[-I Pi Subscript[\[Alpha], 1]]/(Sin[Pi Subscript[\[Alpha], 2]]Sin[Pi(Subscript[\[Alpha], 1]+Subscript[\[Alpha], 2])]),
          Pi^2 Exp[-I Pi Subscript[\[Alpha], 2]]/(Sin[Pi Subscript[\[Alpha], 1]]Sin[Pi(Subscript[\[Alpha], 1]+Subscript[\[Alpha], 2])]),
          Pi^2 Exp[-I Pi(Subscript[\[Alpha], 1]+Subscript[\[Alpha], 2])]/(Sin[Pi Subscript[\[Alpha], 1]]Sin[Pi Subscript[\[Alpha], 2]])};
  Print["2-site coefficients match eq.(2.72): ",Simplify[c2-target]==={0,0,0,0}];
  (* degenerate 4-site examples from the draft *)
  lrr=CutTubings[{"<",">",">"}];
  Print["C_(<,>,>) has 3 tubings with signs (-,+,-): ",
    Length[lrr]==3&&(SgnTubing[#,{"<",">",">"}]&/@lrr)=={-1,1,-1}];
  lrs=CutTubings[{"<",">","="}];
  Print["C_(<,>,=) has 2 tubings with signs (+,-): ",
    Length[lrs]==2&&(SgnTubing[#,{"<",">","="}]&/@lrs)=={1,-1}];
  Print["3-site degenerate graph (<,>): |C_g| = ",Length[CutTubings[{"<",">"}]],
    ", coefficient = ",Simplify[PhysCoeffRule[{"<",">"}]]];
  g4=aDec[4];
  Print["closed ternary sum equals soft recursion through 4 sites: ",
    And@@(TrueQ[Simplify[PhysCoeffClosed[#]-PhysCoeffRule[#]]===0]&/@g4)];
];


XY2z[siten_Integer]:={Subscript[X, 0]->0,Subscript[X, i_]/;0<i<=siten:>(Subscript[z, 2i]+Subscript[z, 2i+1])/2-Sum[Subscript[X, j],{j,1,i-1}],Subscript[z, 2siten+1]:>Subscript[z, 2siten],Subscript[Y, a_,b_]/;a===b-1&&1<=a<b<=siten:>(Subscript[z, 2a]-Subscript[z, 2a+1])/2};



(* ======================================================================
   MOVED HERE FROM symbology.m, 2026-07-28: cosmology-specific material.
   symbology.m now holds only generic MPL / symbol operations.
   ====================================================================== *)

(* 2-site nad 3-site hypergeomatric: *)

(* 2-site: *)
P2[a_Integer, b_Integer] /; a > b = 0;
P2[1, 1] = Gamma[Subscript[\[Alpha], 1]]*(Gamma[Subscript[\[Alpha], 2]]/Gamma[Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]])*(-Subscript[X, 1] - Subscript[X, 2])^(Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]);
P2[2, 2] = (-Subscript[X, 1] - Subscript[Y, 1, 2])^Subscript[\[Alpha], 1]*(-Subscript[X, 2] + Subscript[Y, 1, 2])^Subscript[\[Alpha], 2];
P2[3, 3] = (-Subscript[X, 1] + Subscript[Y, 1, 2])^Subscript[\[Alpha], 1]*(-Subscript[X, 2] - Subscript[Y, 1, 2])^Subscript[\[Alpha], 2];
P2[4, 4] = (-Subscript[X, 1] - Subscript[Y, 1, 2])^Subscript[\[Alpha], 1]*(-Subscript[X, 2] - Subscript[Y, 1, 2])^Subscript[\[Alpha], 2];
P2[1, 2] = (-P2[1, 1])*Subscript[\[Alpha], 1]*Subscript[\[Alpha], 2]*(Gamma[Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]]/Gamma[2 + Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]])*Hypergeometric2F1[1, Subscript[\[Alpha], 1] + 1, Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2] + 2, (Subscript[X, 1] + Subscript[X, 2])/(Subscript[X, 1] + Subscript[Y, 1, 2])]*((Subscript[X, 1] + Subscript[X, 2])/(Subscript[X, 1] + Subscript[Y, 1, 2]));
P2[1, 3] = (-P2[1, 1])*Subscript[\[Alpha], 1]*Subscript[\[Alpha], 2]*(Gamma[Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]]/Gamma[2 + Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]])*Hypergeometric2F1[1, Subscript[\[Alpha], 2] + 1, Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2] + 2, (Subscript[X, 1] + Subscript[X, 2])/(Subscript[X, 2] + Subscript[Y, 1, 2])]*((Subscript[X, 1] + Subscript[X, 2])/(Subscript[X, 2] + Subscript[Y, 1, 2]));
P2[1, 4] = P2[2, 3] = P2[2, 4] = P2[3, 4] = 0;
func2site = (-Pi)*(E^(Pi*I*(Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]))/Sin[Pi*(Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2])])*(P2[1, 2] + P2[1, 3]) + Pi^2*(1/(E^(Pi*I*Subscript[\[Alpha], 1])*(Sin[Pi*Subscript[\[Alpha], 2]]*Sin[Pi*(Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2])])))*P2[2, 2] + Pi^2*(1/(E^(Pi*I*Subscript[\[Alpha], 1])*(Sin[Pi*Subscript[\[Alpha], 1]]*Sin[Pi*(Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2])])))*P2[3, 3] - Pi^2*(1/(E^(Pi*I*(Subscript[\[Alpha], 1] + Subscript[\[Alpha], 2]))*(Sin[Pi*Subscript[\[Alpha], 1]]*Sin[Pi*Subscript[\[Alpha], 2]])))*P2[4, 4];

(* 3-site: *)
P2chainZ1 = Table[P2[m, n], {m, 3}, {n, 3}];
P2chainZ2 = P2chainZ1 /. {Subscript[\[Alpha], i_] :> Subscript[\[Alpha], i + 1], Subscript[X, i_] :> Subscript[X, i + 1], Subscript[Y, 1, 2] -> Subscript[Y, 2, 3]};
P3Z1 = (X[1] + Y[1, 2])^a[1]*(X[2] + Y[1, 2] + Y[2, 3])^a[2]*(X[3] + Y[2, 3])^a[3] /. (ff_)[m___] :> Subscript[ff, m] /; MemberQ[{X, Y, a}, ff] /. a -> \[Alpha];
P3Z2 = P2chainZ1*(X[1] + X[2] + Y[2, 3])^a[3] /. (ff_)[m___] :> Subscript[ff, m] /; MemberQ[{X, Y, a}, ff] /. a -> \[Alpha];
P3Z3 = (X[2] + X[3] + Y[1, 2])^a[1]*P2chainZ2 /. (ff_)[m___] :> Subscript[ff, m] /; MemberQ[{X, Y, a}, ff] /. a -> \[Alpha];
diagPZ4 = {((Gamma[a[1]]*Gamma[a[2]]*Gamma[a[3]])/Gamma[a[1] + a[2] + a[3]])*(X[1] + X[2] + X[3])^(a[1] + a[2] + a[3]), ((Gamma[a[2]]*Gamma[a[3]])/Gamma[a[2] + a[3]])*(X[1] - Y[1, 2])^a[1]*(X[2] + X[3] + Y[1, 2])^(a[2] + a[3]), ((Gamma[a[2]]*Gamma[a[3]])/Gamma[a[2] + a[3]])*(X[1] + Y[1, 2])^a[1]*(X[2] + X[3] - Y[1, 2])^(a[2] + a[3]), ((Gamma[a[1]]*Gamma[a[2]])/Gamma[a[1] + a[2]])*(X[1] + X[2] - Y[2, 3])^(a[1] + a[2])*(X[3] + Y[2, 3])^a[3], ((Gamma[a[1]]*Gamma[a[2]])/Gamma[a[1] + a[2]])*(X[1] + X[2] + Y[2, 3])^(a[1] + a[2])*(X[3] - Y[2, 3])^a[3], (X[1] - Y[1, 2])^a[1]*(X[2] + Y[1, 2] - Y[2, 3])^a[2]*(X[3] + Y[2, 3])^a[3], (X[1] - Y[1, 2])^a[1]*(X[2] + Y[1, 2] + Y[2, 3])^a[2]*(X[3] - Y[2, 3])^a[3], (X[1] + Y[1, 2])^a[1]*(X[2] - Y[1, 2] - Y[2, 3])^a[2]*(X[3] + Y[2, 3])^a[3], (X[1] + Y[1, 2])^a[1]*(X[2] - Y[1, 2] + Y[2, 3])^a[2]*(X[3] - Y[2, 3])^a[3]} /. (ff_)[m___] :> Subscript[ff, m] /; MemberQ[{X, Y, a}, ff] /. a -> \[Alpha];
F2Tilde[a_, b_, c_, z_] := z*Hypergeometric2F1[a, b, c, z];
FBTilde[a_, b_, c_, d_, e_, z1_, z2_] := z1*z2*AppellF3[a, b, c, d, e, z1, z2];
Poff89 = a[1]*(a[2] + a[3])*Gamma[a[1] + a[2] + a[3]]*F2Tilde[1, a[1] + 1, a[1] + a[2] + a[3] + 2, (X[1] + X[2] + X[3])/(X[1] - Y[1, 2])];
Poff810 = -Poff89 /. {Y[1, 2] -> -Y[1, 2]};
Poff811 = -Poff89 /. {a[1] -> a[3], a[3] -> a[1], X[1] -> X[3], X[3] -> X[1], Y[1, 2] -> -Y[2, 3]};
Poff812 = Poff89 /. {a[1] -> a[3], a[3] -> a[1], X[1] -> X[3], X[3] -> X[1], Y[1, 2] -> Y[2, 3]};
Poff813 = ((a[1]*a[2]*a[3]*Gamma[a[1] + a[2] + a[3]])/Gamma[3 + a[1] + a[2] + a[3]])*FBTilde[1, 1, a[1] + 1, a[3] + 1, a[1] + a[2] + a[3] + 3, (X[1] + X[2] + X[3])/(X[1] - Y[1, 2]), (X[1] + X[2] + X[3])/(X[3] + Y[2, 3])];
Poff814 = (-(a[1]*a[2]*a[3]*Gamma[a[1] + a[2] + a[3]])/Gamma[3 + a[1] + a[2] + a[3]])*(FBTilde[1, 1, a[1] + 1, a[2] + 1, a[2] + a[1] + a[3] + 3, (X[1] + X[2] + X[3])/(X[1] - Y[1, 2]), (X[1] + X[2] + X[3])/(X[2] + Y[1, 2] + Y[2, 3])] + FBTilde[1, 1, a[2] + 1, a[3] + 1, a[1] + a[2] + a[3] + 3, (X[1] + X[2] + X[3])/(X[2] + Y[1, 2] + Y[2, 3]), (X[1] + X[2] + X[3])/(X[3] - Y[2, 3])]);
Poff815 = Poff813 /. {Y[1, 2] -> -Y[1, 2]};
Poff816 = Poff813 /. {Y[1, 2] -> -Y[1, 2], Y[2, 3] -> -Y[2, 3]};
P3Z48 = {1, Poff89, Poff810, Poff811, Poff812, Poff813, Poff814, Poff815, Poff816}*diagPZ4[[1]] /. (ff_)[m___] :> Subscript[ff, m] /; MemberQ[{X, Y, a}, ff] /. a -> \[Alpha];
P3Z49 = {0, diagPZ4[[2]], 0, 0, 0, (Subscript[X, 1] - Subscript[Y, 1, 2])^Subscript[\[Alpha], 1]*(P2[1, 2] /. {Subscript[X, 1] -> Subscript[X, 3], Subscript[Y, 1, 2] -> Subscript[Y, 2, 3], Subscript[X, 2] -> Subscript[X, 2] + Subscript[Y, 1, 2], Subscript[\[Alpha], 1] -> Subscript[\[Alpha], 3]}), (Subscript[X, 1] - Subscript[Y, 1, 2])^Subscript[\[Alpha], 1]*(P2[1, 3] /. {Subscript[X, 1] -> Subscript[X, 3], Subscript[Y, 1, 2] -> Subscript[Y, 2, 3], Subscript[X, 2] -> Subscript[X, 2] + Subscript[Y, 1, 2], Subscript[\[Alpha], 1] -> Subscript[\[Alpha], 3]}), 0, 0} /. (ff_)[m___] :> Subscript[ff, m] /; MemberQ[{X, Y, a}, ff] /. a -> \[Alpha];
P3Z410 = {0, 0, diagPZ4[[3]], 0, 0, 0, 0, (Subscript[X, 1] + Subscript[Y, 1, 2])^Subscript[\[Alpha], 1]*(P2[1, 2] /. {Subscript[X, 1] -> Subscript[X, 3], Subscript[Y, 1, 2] -> Subscript[Y, 2, 3], Subscript[X, 2] -> Subscript[X, 2] - Subscript[Y, 1, 2], Subscript[\[Alpha], 1] -> Subscript[\[Alpha], 3]}), (Subscript[X, 1] + Subscript[Y, 1, 2])^Subscript[\[Alpha], 1]*(P2[1, 3] /. {Subscript[X, 1] -> Subscript[X, 3], Subscript[Y, 1, 2] -> Subscript[Y, 2, 3], Subscript[X, 2] -> Subscript[X, 2] - Subscript[Y, 1, 2], Subscript[\[Alpha], 1] -> Subscript[\[Alpha], 3]})};
P3Z411 = {0, 0, 0, diagPZ4[[4]], 0, (Subscript[X, 3] + Subscript[Y, 2, 3])^Subscript[\[Alpha], 3]*(P2[1, 3] /. {Subscript[X, 2] -> Subscript[X, 2] - Subscript[Y, 2, 3]}), 0, (Subscript[X, 3] + Subscript[Y, 2, 3])^Subscript[\[Alpha], 3]*(P2[1, 2] /. {Subscript[X, 2] -> Subscript[X, 2] - Subscript[Y, 2, 3]}), 0};
P3Z412 = {0, 0, 0, 0, diagPZ4[[5]], 0, (Subscript[X, 3] - Subscript[Y, 2, 3])^Subscript[\[Alpha], 3]*(P2[1, 3] /. {Subscript[X, 2] -> Subscript[X, 2] + Subscript[Y, 2, 3]}), 0, (Subscript[X, 3] - Subscript[Y, 2, 3])^Subscript[\[Alpha], 3]*(P2[1, 2] /. {Subscript[X, 2] -> Subscript[X, 2] + Subscript[Y, 2, 3]})};
P3Z413 = {0, 0, 0, 0, 0, 1, 0, 0, 0}*diagPZ4[[6]];
P3Z414 = {0, 0, 0, 0, 0, 0, 1, 0, 0}*diagPZ4[[7]];
P3Z415 = {0, 0, 0, 0, 0, 0, 0, 1, 0}*diagPZ4[[8]];
P3Z416 = {0, 0, 0, 0, 0, 0, 0, 0, 1}*diagPZ4[[9]];
P3Z4 = {P3Z48, P3Z49, P3Z410, P3Z411, P3Z412, P3Z413, P3Z414, P3Z415, P3Z416};
P3Matrix = Normal[BlockDiagonalMatrix[{{{P3Z1}}, P3Z2, P3Z3, P3Z4}]];

(* for frw basis: *)

(* map : *)
(* graph <-> index maps *)
g2 = Association[1 -> "=", 2 -> "->", 3 -> "<-", 4 -> "."];
g3 = Association[1 -> {".", "."}, 2 -> {"=", "."}, 3 -> {"->", "."}, 4 -> {"<-", "."}, 5 -> {".", "="}, 6 -> {".", "->"}, 7 -> {".", "<-"}, 8 -> {"=", "="}, 9 -> {"<-", "="}, 10 -> {"->", "="}, 11 -> {"=", "<-"}, 12 -> {"=", "->"}, 13 -> {"<-", "<-"}, 14 -> {"<-", "->"}, 15 -> {"->", "<-"}, 16 -> {"->", "->"}];
g2inv = AssociationThread[Values[g2], Keys[g2]];
g3inv = AssociationThread[Values[g3], Keys[g3]];
ppair2[ga_, gb_] := PP2[g2inv[ga], g2inv[gb]];
ppair3[ga_, gb_] := PP3[g3inv[ga], g3inv[gb]];

(* ---------- matrix / graph predicates used by the tree ansatz ---------- *)
SymmetricQ[m_] := SymmetricMatrixQ[m];

(* ===================== ansatz for chain symbols ===================== *)
ChainPartition[list_List] := Block[{kk = Length[list]}, (SortBy[#1, Length] & )[Join[{{Table[list[[i]], {i, kk}]}}, Table[Sequence @@ (Join[{Table[list[[j]], {j, 1, i}]}, #1] & ) /@ ChainPartition[Table[list[[jj]], {jj, i + 1, kk}]], {i, kk - 1}]]]]; 
CloseChainSymbol1less[{Xvar_}] := 1; 
CloseChainSymbol1less[{XYvar1_, XYvar2_, XYvar3_}] := Tensor[(XYvar1 + XYvar2)/(XYvar3 - XYvar2)] + Tensor[(XYvar3 + XYvar2)/(XYvar1 - XYvar2)]; 
CloseChainSymbol1less[xychain_List] /; OddQ[Length[xychain]] && Length[xychain] > 3 := Block[{pinlist = Table[i, {i, 1, (Length[xychain] - 1)/2}]}, Sum[(Expand[CloseChainSymbol1less[Join[xychain[[1 ;; 2*pin - 2]], {xychain[[2*pin - 1]] + xychain[[2*pin]]}]]*CloseChainSymbol1less[Join[{xychain[[2*pin + 1]] - xychain[[2*pin]]}, xychain[[2*pin + 2 ;; -1]]]]] /. Tensor[a__] :> ShuffleCiTi[a] /. Tens[a__] :> ShuffleCiTi[a] /. ShuffleCiTi -> Tensor /. ElTens[ax__] :> ax /. Tensor[xxa__] :> Prepend[Tensor[xxa], (Total[xychain[[1 ;; 2*pin - 1 ;; 2]]] + xychain[[2*pin]])/(Total[xychain[[2*pin + 1 ;; -1 ;; 2]]] - xychain[[2*pin]])]) + (Expand[CloseChainSymbol1less[Join[xychain[[1 ;; 2*pin - 2]], {xychain[[2*pin - 1]] - xychain[[2*pin]]}]]*CloseChainSymbol1less[Join[{xychain[[2*pin]] + xychain[[2*pin + 1]]}, xychain[[2*pin + 2 ;; -1]]]]] /. Tensor[a__] :> ShuffleCiTi[a] /. Tens[a__] :> ShuffleCiTi[a] /. ShuffleCiTi -> Tensor /. ElTens[ax__] :> ax /. Tensor[xxa__] :> Prepend[Tensor[xxa], (Total[xychain[[2*pin + 1 ;; -1 ;; 2]]] + xychain[[2*pin]])/(Total[xychain[[1 ;; 2*pin - 1 ;; 2]]] - xychain[[2*pin]])]), {pin, pinlist}]]; 
CloseChainSymbol1less[xychain_List, 0] := CloseChainSymbol1less[xychain]; 
CloseChainSymbol1less[{Xvar_}, ntwist_Integer] /; ntwist > 0 := Tensor @@ Table[Xvar, ntwist]; 
CloseChainSymbol1less[{XYvar1_, XYvar2_, XYvar3_}, ntwist_Integer] /; ntwist > 0 := Sum[2^itwist*Tensor[Sequence @@ Table[XYvar1 + XYvar3, itwist], (XYvar1 + XYvar2)/(XYvar3 - XYvar2), Sequence @@ Table[(XYvar1 + XYvar2)*(XYvar3 - XYvar2), ntwist - itwist]] + 2^itwist*Tensor[Sequence @@ Table[XYvar1 + XYvar3, itwist], (XYvar3 + XYvar2)/(XYvar1 - XYvar2), Sequence @@ Table[(XYvar3 + XYvar2)*(XYvar1 - XYvar2), ntwist - itwist]], {itwist, 0, ntwist}]; 
CloseChainSymbol1less[xychain_List, ntwist_Integer] /; OddQ[Length[xychain]] && Length[xychain] > 3 && ntwist > 0 := Block[{pinlist = Table[i, {i, 1, (Length[xychain] - 1)/2}]}, Sum[((Length[xychain] + 1)/2)^itwist*Sum[(Expand[CloseChainSymbol1less[Join[xychain[[1 ;; 2*pin - 2]], {xychain[[2*pin - 1]] + xychain[[2*pin]]}], isubtwist]*CloseChainSymbol1less[Join[{xychain[[2*pin + 1]] - xychain[[2*pin]]}, xychain[[2*pin + 2 ;; -1]]], ntwist - itwist - isubtwist]] /. Tensor[a__] :> ShuffleCiTi[a] /. Tens[a__] :> ShuffleCiTi[a] /. ShuffleCiTi -> Tensor /. ElTens[ax__] :> ax /. Tensor[xxa__] :> Prepend[Tensor[xxa], Tensor[Sequence @@ Table[Total[xychain[[1 ;; -1 ;; 2]]], itwist], (Total[xychain[[1 ;; 2*pin - 1 ;; 2]]] + xychain[[2*pin]])/(Total[xychain[[2*pin + 1 ;; -1 ;; 2]]] - xychain[[2*pin]])]]) + (Expand[CloseChainSymbol1less[Join[xychain[[1 ;; 2*pin - 2]], {xychain[[2*pin - 1]] - xychain[[2*pin]]}], isubtwist]*CloseChainSymbol1less[Join[{xychain[[2*pin]] + xychain[[2*pin + 1]]}, xychain[[2*pin + 2 ;; -1]]], ntwist - itwist - isubtwist]] /. Tensor[a__] :> ShuffleCiTi[a] /. Tens[a__] :> ShuffleCiTi[a] /. ShuffleCiTi -> Tensor /. ElTens[ax__] :> ax /. Tensor[xxa__] :> Prepend[Tensor[xxa], Tensor[Sequence @@ Table[Total[xychain[[1 ;; -1 ;; 2]]], itwist], (Total[xychain[[2*pin + 1 ;; -1 ;; 2]]] + xychain[[2*pin]])/(Total[xychain[[1 ;; 2*pin - 1 ;; 2]]] - xychain[[2*pin]])]]), {pin, pinlist}], {itwist, 0, ntwist}, {isubtwist, 0, ntwist - itwist}]]; 
ChainSymbol[{}] := 1; 
ChainSymbol[{Xvar_}] := Tensor[Xvar]; 
ChainSymbol[xychain_List] /; OddQ[Length[xychain]] && Length[xychain] > 1 := Block[{pinpairlist = Flatten[Table[pinpair[ii, jj], {ii, 0, (Length[xychain] - 1)/2}, {jj, ii + 1, (Length[xychain] + 1)/2}]] /. pinpair -> List, xychainnew = Join[{0}, xychain, {0}]}, Sum[Expand[If[pinp[[1]] == 0, 1, -ChainSymbol[Join[xychain[[1 ;; 2*pinp[[1]] - 2]], {xychain[[2*pinp[[1]] - 1]] + xychain[[2*pinp[[1]]]]}]] + ChainSymbol[Join[xychain[[1 ;; 2*pinp[[1]] - 2]], {xychain[[2*pinp[[1]] - 1]] - xychain[[2*pinp[[1]]]]}]]]*If[pinp[[2]] == (Length[xychain] + 1)/2, 1, -ChainSymbol[Join[{xychain[[2*pinp[[2]] + 1]] + xychain[[2*pinp[[2]]]]}, xychain[[2*pinp[[2]] + 2 ;; -1]]]] + ChainSymbol[Join[{xychain[[2*pinp[[2]] + 1]] - xychain[[2*pinp[[2]]]]}, xychain[[2*pinp[[2]] + 2 ;; -1]]]]]*CloseChainSymbol1less[xychainnew[[2*pinp[[1]] + 1 ;; 2*pinp[[2]] + 1]] . Join[{Join[{1}, Table[0, 2*pinp[[2]] - 2*pinp[[1]] - 2]]}, IdentityMatrix[2*pinp[[2]] - 2*pinp[[1]] - 1], {Join[Table[0, 2*pinp[[2]] - 2*pinp[[1]] - 2], {1}]}]]] //. shuffleexpand /. ShuffleCiTi -> Tensor /. ElTens[ax__] :> ax /. Tensor[xxa__] :> Prepend[Tensor[xxa], Total[xychainnew[[2*pinp[[1]] + 2 ;; 2*pinp[[2]] ;; 2]]] + xychainnew[[2*pinp[[1]] + 1]] + xychainnew[[2*pinp[[2]] + 1]]], {pinp, pinpairlist}]]; 
ChainSymbol[xychain_List, 0] := ChainSymbol[xychain]; 
ChainSymbol[{}, 0] := 1; 
ChainSymbol[{}, ntwist_Integer] /; ntwist > 0 := 0; 
ChainSymbol[{Xvar_}, ntwist_Integer] /; ntwist > 0 := Tensor @@ Table[Xvar, ntwist + 1]; 
ChainSymbol[xychain_List, ntwist_Integer] /; OddQ[Length[xychain]] && Length[xychain] > 1 && ntwist > 0 := Block[{pinpairlist = Flatten[Table[pinpair[ii, jj], {ii, 0, (Length[xychain] - 1)/2}, {jj, ii + 1, (Length[xychain] + 1)/2}]] /. pinpair -> List, xychainnew = Join[{0}, xychain, {0}]}, Sum[Sum[Expand[If[pinp[[1]] == 0, If[ntwist - isubtwist1 - isubtwist2 > 0, 0, 1], -ChainSymbol[Join[xychain[[1 ;; 2*pinp[[1]] - 2]], {xychain[[2*pinp[[1]] - 1]] + xychain[[2*pinp[[1]]]]}], ntwist - isubtwist1 - isubtwist2] + ChainSymbol[Join[xychain[[1 ;; 2*pinp[[1]] - 2]], {xychain[[2*pinp[[1]] - 1]] - xychain[[2*pinp[[1]]]]}], ntwist - isubtwist1 - isubtwist2]]*If[pinp[[2]] == (Length[xychain] + 1)/2, If[isubtwist2 > 0, 0, 1], -ChainSymbol[Join[{xychain[[2*pinp[[2]] + 1]] + xychain[[2*pinp[[2]]]]}, xychain[[2*pinp[[2]] + 2 ;; -1]]], isubtwist2] + ChainSymbol[Join[{xychain[[2*pinp[[2]] + 1]] - xychain[[2*pinp[[2]]]]}, xychain[[2*pinp[[2]] + 2 ;; -1]]], isubtwist2]]*CloseChainSymbol1less[xychainnew[[2*pinp[[1]] + 1 ;; 2*pinp[[2]] + 1]] . Join[{Join[{1}, Table[0, 2*pinp[[2]] - 2*pinp[[1]] - 2]]}, IdentityMatrix[2*pinp[[2]] - 2*pinp[[1]] - 1], {Join[Table[0, 2*pinp[[2]] - 2*pinp[[1]] - 2], {1}]}], isubtwist1]] //. {Tensor[a__] :> ShuffleCiTi[a], Tens[a__] :> ShuffleCiTi[a], ElTens[ax__] :> ax, (sct1_)*((sct2___) + ShuffleCiTi[cc___]) :> Expand[sct1*(sct2 + ShuffleCiTi[cc])]} /. ShuffleCiTi -> Tensor /. Tensor[xxa__] :> Prepend[Tensor[xxa], Total[xychainnew[[2*pinp[[1]] + 2 ;; 2*pinp[[2]] ;; 2]]] + xychainnew[[2*pinp[[1]] + 1]] + xychainnew[[2*pinp[[2]] + 1]]], {pinp, pinpairlist}], {isubtwist1, 0, ntwist}, {isubtwist2, 0, ntwist - isubtwist1}]]; 

(* ===================== ansatz for tree symbols ===================== *)
ConnectedEntries[mat_, nilist_List] /; SymmetricQ[mat] && AllTrue[nilist, #1 <= Length[mat] & ] := If[Sort[nilist] === Range[Length[mat]], Range[Length[mat]], Block[{newni = nilist}, Table[If[mat[[ni,j]] =!= 0, AppendTo[newni, j]], {j, Complement[Range[Length[mat]], nilist]}, {ni, nilist}]; If[Sort[newni] === Sort[nilist], Sort[newni], ConnectedEntries[mat, newni]]]]
BlockDecomp[mat_] /; SymmetricQ[mat] := Block[{len = Length[mat], connectedto1 = Sort[ConnectedEntries[mat, {1}]]}, If[connectedto1 === Range[Length[mat]], {mat}, Join[{mat[[connectedto1,connectedto1]]}, BlockDecomp[mat[[Complement[Range[len], connectedto1],Complement[Range[len], connectedto1]]]]]]]
BlockIrrQ[mat_] /; SymmetricQ[mat] := Block[{len = Length[mat], connectedto1 = Sort[ConnectedEntries[mat, {1}]]}, If[connectedto1 === Range[Length[mat]], True, False]]; 
TreeMatrixQ[mat_] := SymmetricMatrixQ[mat] && AllTrue[BlockDecomp[mat], Count[Flatten[#1], Except[0]] === 3*Length[#1] - 2 & ]; 
DisjointMatrixClose[matr_, lists_List] /; TreeMatrixQ[matr] && BlockIrrQ[matr] && SubsetQ[Range[Length[matr]], lists] := Block[{outlist = Complement[Range[Length[matr]], lists], premat = matr, boundindlist, finalmatrices = {}}, boundindlist = Subsets[Select[(Flatten[#1, 1] & )[Outer[List, lists, outlist]], (matr[[##1]] & ) @@ #1 =!= 0 & ]]; Do[{premat[[ii,ii]] += matr[[ii,jj]], premat[[jj,jj]] += -matr[[ii,jj]], premat[[ii,jj]] -= matr[[ii,jj]], premat[[jj,ii]] -= matr[[jj,ii]]}, {ii, lists}, {jj, outlist}]; premat]; 
CloseTreeSymbol1less[{{XXX_}}] := 1; 
CloseTreeSymbol1less[{{XY1_, YY_}, {YY_, XY2_}}] := Tensor[(XY1 + YY)/(XY2 - YY)] + Tensor[(XY2 + YY)/(XY1 - YY)]; 
CloseTreeSymbol1less[mat_] /; TreeMatrixQ[mat] && BlockIrrQ[mat] && Length[mat] > 2 := Block[{len = Length[mat], landedtublist = Select[Subsets[Range[Length[mat]]], BlockIrrQ[mat[[#1,#1]]] && (Count[#1, Except[0]] == 1 & )[Flatten[mat[[#1,Complement[Range[Length[mat]], #1]]]]] & ], newmatlist}, newmatlist = Table[DisjointMatrixClose[mat, landedtub], {landedtub, landedtublist}]; Sum[CloseTreeSymbol1less[newmatlist[[iii]][[landedtublist[[iii]],landedtublist[[iii]]]]]*CloseTreeSymbol1less[newmatlist[[iii]][[Complement[Range[len], landedtublist[[iii]]],Complement[Range[len], landedtublist[[iii]]]]]] //. shuffleexpand /. ShuffleCiTi -> Tensor /. Tensor[xxa__] :> Prepend[Tensor[xxa], Tr[newmatlist[[iii]][[landedtublist[[iii]],landedtublist[[iii]]]]]/Tr[newmatlist[[iii]][[Complement[Range[len], landedtublist[[iii]]],Complement[Range[len], landedtublist[[iii]]]]]]], {iii, Length[landedtublist]}]]; 
CloseTreeSymbol1less[xychain_List, 0] := CloseTreeSymbol1less[xychain]; 
CloseTreeSymbol1less[{{Xvar_}}, ntwist_Integer] /; ntwist > 0 := Tensor @@ Table[Xvar, ntwist]; 
CloseTreeSymbol1less[{{XYvar1_, XYvar2_}, {XYvar2_, XYvar3_}}, ntwist_Integer] /; ntwist > 0 := Sum[2^itwist*Tensor[Sequence @@ Table[XYvar1 + XYvar3, itwist], (XYvar1 + XYvar2)/(XYvar3 - XYvar2), Sequence @@ Table[(XYvar1 + XYvar2)*(XYvar3 - XYvar2), ntwist - itwist]] + 2^itwist*Tensor[Sequence @@ Table[XYvar1 + XYvar3, itwist], (XYvar3 + XYvar2)/(XYvar1 - XYvar2), Sequence @@ Table[(XYvar3 + XYvar2)*(XYvar1 - XYvar2), ntwist - itwist]], {itwist, 0, ntwist}]; 
CloseTreeSymbol1less[mat_, ntwist_Integer] /; ntwist > 0 && TreeMatrixQ[mat] && BlockIrrQ[mat] && Length[mat] > 2 := Block[{len = Length[mat], landedtublist = Select[Subsets[Range[Length[mat]]], BlockIrrQ[mat[[#1,#1]]] && (Count[#1, Except[0]] == 1 & )[Flatten[mat[[#1,Complement[Range[Length[mat]], #1]]]]] & ], newmatlist}, newmatlist = Table[DisjointMatrixClose[mat, landedtub], {landedtub, landedtublist}]; Sum[len^isubtwist1*Sum[CloseTreeSymbol1less[newmatlist[[iii]][[landedtublist[[iii]],landedtublist[[iii]]]], ntwist - isubtwist1 - isubtwist2]*CloseTreeSymbol1less[newmatlist[[iii]][[Complement[Range[len], landedtublist[[iii]]],Complement[Range[len], landedtublist[[iii]]]]], isubtwist2] //. shuffleexpand /. ShuffleCiTi -> Tensor /. Tensor[xxa__] :> Prepend[Tensor[xxa], Tensor[Sequence @@ Table[Tr[mat], isubtwist1], Tr[newmatlist[[iii]][[landedtublist[[iii]],landedtublist[[iii]]]]]/Tr[newmatlist[[iii]][[Complement[Range[len], landedtublist[[iii]]],Complement[Range[len], landedtublist[[iii]]]]]]]], {iii, Length[landedtublist]}], {isubtwist1, 0, ntwist}, {isubtwist2, 0, ntwist - isubtwist1}]]; 
DisjointMatrix[matr_, lists_List] /; TreeMatrixQ[matr] && BlockIrrQ[matr] && SubsetQ[Range[Length[matr]], lists] := Block[{outlist = Complement[Range[Length[matr]], lists], premat = matr, boundindlist, finalmatrices = {}}, boundindlist = Subsets[Select[(Flatten[#1, 1] & )[Outer[List, lists, outlist]], (matr[[##1]] & ) @@ #1 =!= 0 & ]]; Do[{premat = matr, Do[{premat[[ii,ii]] += matr[[ii,jj]], premat[[jj,jj]] += If[MemberQ[boundinds, {ii, jj}], -1, 1]*matr[[ii,jj]], premat[[ii,jj]] -= matr[[ii,jj]], premat[[jj,ii]] -= matr[[jj,ii]]}, {ii, lists}, {jj, outlist}], AppendTo[finalmatrices, {premat, (-1)^(Length[boundinds] - Log2[Length[boundindlist]])}]}, {boundinds, boundindlist}]; finalmatrices]; 
TreeSymbol[{}] := 1; 
TreeSymbol[{{XXX_}}] := Tensor[XXX]; 
TreeSymbol[mat_] /; TreeMatrixQ[mat] &&  !BlockIrrQ[mat] && Length[mat] > 1 := (Times @@ #1 & )[TreeSymbol /@ BlockDecomp[mat]] //. shuffleexpand /. ShuffleCiTi -> Tensor; 
TreeSymbol[mat_] /; TreeMatrixQ[mat] && BlockIrrQ[mat] && Length[mat] > 1 := Block[{len = Length[mat], tublist = Select[Subsets[Range[Length[mat]]], BlockIrrQ[mat[[#1,#1]]] & ], newmatlist}, newmatlist = Table[DisjointMatrix[mat, tub], {tub, tublist}]; Sum[CloseTreeSymbol1less[newmatlist[[iii,jjj,1]][[tublist[[iii]],tublist[[iii]]]]]*TreeSymbol[newmatlist[[iii,jjj,1]][[Complement[Range[len], tublist[[iii]]],Complement[Range[len], tublist[[iii]]]]]]*newmatlist[[iii,jjj,2]] //. shuffleexpand /. ShuffleCiTi -> Tensor /. Tensor[xxa__] :> Prepend[Tensor[xxa], Tr[newmatlist[[iii,jjj,1]][[tublist[[iii]],tublist[[iii]]]]]], {iii, Length[tublist]}, {jjj, Length[newmatlist[[iii]]]}]]; 
TreeSymbol[mat_, 0] := TreeSymbol[mat]; 
TreeSymbol[{}, 0] := 1; 
TreeSymbol[{}, ntwist_Integer] /; ntwist > 0 := 0; 
TreeSymbol[{{XXX_}}, ntwist_Integer] /; ntwist > 0 := Tensor @@ Table[XXX, ntwist + 1]; 
TreeSymbol[mat_, ntwist_Integer] /; ntwist > 0 && TreeMatrixQ[mat] &&  !BlockIrrQ[mat] && Length[mat] > 1 := Block[{blocks = BlockDecomp[mat], blocknum, levels}, blocknum = Length[blocks]; levels = Flatten[Permutations /@ (IntegerPartitions[ntwist + blocknum, {blocknum}] - 1), 1]; Total[(Times @@ (TreeSymbol @@ #1 & ) /@ Transpose[{blocks, #1}] & ) /@ levels] //. shuffleexpand /. ShuffleCiTi -> Tensor]; 
TreeSymbol[mat_, ntwist_Integer] /; ntwist > 0 && TreeMatrixQ[mat] && BlockIrrQ[mat] && Length[mat] > 1 := Block[{len = Length[mat], tublist = Select[Subsets[Range[Length[mat]]], BlockIrrQ[mat[[#1,#1]]] & ], newmatlist}, newmatlist = Table[DisjointMatrix[mat, tub], {tub, tublist}]; Sum[Sum[CloseTreeSymbol1less[newmatlist[[iii,jjj,1]][[tublist[[iii]],tublist[[iii]]]], isubtwist1]*TreeSymbol[newmatlist[[iii,jjj,1]][[Complement[Range[len], tublist[[iii]]],Complement[Range[len], tublist[[iii]]]]], ntwist - isubtwist1]*newmatlist[[iii,jjj,2]] //. shuffleexpand /. ShuffleCiTi -> Tensor /. Tensor[xxa__] :> Prepend[Tensor[xxa], Tr[newmatlist[[iii,jjj,1]][[tublist[[iii]],tublist[[iii]]]]]], {iii, Length[tublist]}, {jjj, Length[newmatlist[[iii]]]}], {isubtwist1, 0, ntwist}]]; 
