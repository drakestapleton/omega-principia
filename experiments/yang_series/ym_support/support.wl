(* Independent exact arithmetic checks. Run in the replication directory
   after unpacking ym-proofs.tar.gz. No optimization or network is needed. *)
ClearAll["Global`*"];
base=FileNameJoin[{"yang","evidence","moving_window"}];
read[name_]:=Module[{a=ReadList[FileNameJoin[{base,name}],Number]},
  If[!VectorQ[a,IntegerQ],Abort[]];a];
p0=read["support-input.txt"];p=Partition[Rest[p0],7];
If[First[p0]!=9||Length[p]!=9,Abort[]];
mat[{a_,b_,c_,d_,e_,f_}]:={{a,b,c},{b,d,e},{c,e,f}};
x=p[[All,1]]/65536;w=mat/@p[[All,2;;]];
ff[k_]:=Sum[(1-x[[i]])^2 (x[[i]]^k+x[[i]]^(6-k))w[[i]],{i,9}];
m={ff[0]+3ff[2],2ff[1]+2ff[3],4ff[2],4ff[3]};
h0=ArrayFlatten[{{m[[1]],m[[2]]},{m[[2]],m[[3]]}}];h1=ArrayFlatten[{{m[[2]],m[[3]]},{m[[3]],m[[4]]}}];
inv[z_]:=z/(1+Sqrt[1-z^2]);tr[r_]:=2r/(1+r^2);
forms[name_]:=Transpose/@Partition[Partition[
  10^6 read[name<>".matrix"]+read[name<>".correction"],4],6];
runs=forms/@{"matched","path1","test2"};
ns={120,1000,1000};
sc={10^13,10^14,10^15,10^15,10^16,10^17};
mu=Table[Mean[runs[[i,All,k]]]/ns[[i]],{i,3},{k,4}];
co=Table[Covariance[runs[[i,All,k]]]/(ns[[i]]^2 Length[runs[[i]]]),{i,3},{k,4}];
six[ma_]:={ma[[1,1]],ma[[1,2]],ma[[1,3]],ma[[2,2]],ma[[2,3]],ma[[3,3]]};
rad=369913/100000;
all=Rest[read["support-archive.in"]];
qdata=Take[all,180];cut=Drop[all,180];
old=read["support.txt"];obs=read["support-archive.txt"];new=Take[obs,32];
If[Length[old]!=86||Length[obs]!=85||Length[all]!=222,Abort[]];
strict[a_]:=SymmetricMatrixQ[a]&&And@@Table[Det[a[[1;;j,1;;j]]]>0,{j,Length[a]}];hasNegativeMinor[a_]:=Or@@Table[Det[a[[1;;j,1;;j]]]<0,{j,Length[a]}];
modulus=1000000007;dd=10^15;
num=Partition[qdata[[1;;24]],6]; gg=Partition[qdata[[25;;60]],6]; hh=Partition[qdata[[61;;96]],6]; dr=Partition[Partition[qdata[[97;;168]],6],4]; cap=Partition[qdata[[169;;180]],4];
piv[a_]:=If[Length[a]==1,{a[[1,1]]},Prepend[piv[a[[1,1]]a[[2;;,2;;]]-Outer[Times,a[[2;;,1]],a[[1,2;;]]]],a[[1,1]]]];
blocks[fa_]:=Module[{m0,m1,m2,m3},{m0,m1,m2,m3}={fa[[1]]+3fa[[3]],2fa[[2]]+2fa[[4]],4fa[[3]],4fa[[4]]};{ArrayFlatten[{{m0,m1},{m1,m2}}],ArrayFlatten[{{m1,m2},{m2,m3}}]}];
{aa0,bb0}=blocks[mat/@num]; {aa1,bb1}=blocks[Table[65536^8 ff[j],{j,0,3}]];
pencil[a_,b_,n_]:=2n dd a-(dd^2+n^2)b;
indices={{1,4},{2,5},{3,6},Range[6]};
a0=And@@Table[With[{s=indices[[j]]},hasNegativeMinor[pencil[aa1,bb1,old[[2j-1]]][[s,s]]]&&strict[pencil[aa1,bb1,old[[2j]]][[s,s]]]&&old[[2j]]==1+old[[2j-1]]],{j,4}];
a1=And[strict[aa1],strict[bb1],Mod[Join[piv[pencil[aa1,bb1,old[[8]]]],Flatten[{aa1,bb1}]],modulus]===Drop[old,8]];
b0=And[And@@(strict/@{gg,hh,aa0,bb0,pencil[aa0,bb0,new[[2]]]}),hasNegativeMinor[pencil[aa0,bb0,new[[1]]]],new[[1]]+1==new[[2]],226122/10^6<=new[[1]]/dd<new[[2]]/dd<=226123/10^6];
row[i_,k_]:=Module[{yy=runs[[i,All,k]],s,h,b,u,t,cc,nb,w,mat1,eps},nb=Length[yy];s=Total[yy];h=nb Transpose[yy].yy-Outer[Times,s,s];b=nb ns[[i]] num[[k]]-s;
mat1=369913^2 h-(nb-1)10^10 Outer[Times,b,b];t=dr[[i,k]];u=cap[[i,k]];w=nb ns[[i]] u-t.s;eps=(nb-1)10^10 w^2-369913^2(t.h.t);
{strict[mat1]&&eps>=0&&w>=0,Last[piv[mat1]],eps}];
margin=Table[row[i,k],{i,3},{k,4}];
tot=Total[Flatten[cap]];
b1=tot<0 && And@@Flatten[margin[[All,All,1]]]&& Mod[Join[{tot},Last[piv[#]]&/@{gg,hh,aa0,bb0,pencil[aa0,bb0,new[[2]]]},Flatten[margin[[All,All,2;;]]]],modulus]===Drop[new,2];
xx=Array[zz,{4,6}];{ga,gb}=blocks[mat/@xx]; dmat=DiagonalMatrix[{100,10,1,100,10,1}];ig=Numerator[tr[226122/10^6]];ih=Denominator[tr[226122/10^6]];
b2=Expand[ih Tr[dmat.gg.dmat.gb]+Tr[dmat.hh.dmat.(ig ga-ih gb)]-Flatten[xx].Flatten[Total[dr]]]===0;
(* Independent arithmetic check for the Wilson table. The cap check uses
   direct variances, not the integer scatter propagated by Omega. *)
extra=Partition[cut,21];
dirs=Partition[Take[#,18],6]&/@extra;
uc=Take[#,-3]&/@extra;
sums=Total/@uc;
usa=First[sums]; usb=-Last[sums];
c0=Total/@dirs=={10^12 UnitVector[6,6],-10^12 UnitVector[6,6]};
capsCheck=Table[Module[{yy=runs[[i,All,k]],v=dirs[[k,i]],vv,m0,u=uc[[k,i]],l},
  l=Length[yy];m0=l ns[[i]] u-Total[yy.v];
  vv=l(l-1)Variance[yy.v];
  {(m0>=0 && m0^2 10^10(l-1)>=369913^2 vv),m0^2 10^10(l-1)-369913^2 vv}],{k,2},{i,3}];
c1=And@@Flatten[capsCheck[[All,All,1]]]&&Mod[Join[Flatten[capsCheck[[All,All,2]]],{usa,usb}],modulus]===Take[obs,{33,40}];
res[n_,r_]:=Module[{x=n^2,y=10^12,p0,q0,b0,d0},
  p0=x y^5+x^5 y;q0=x^6+y^6;{b0,d0}=If[r==0,{x^4,y^4},{r,10^9}];
  27 (q0 usb-p0 usa)y^4 d0-4(q0-p0)x^4 (32*10^32) b0];
rows=Partition[Drop[obs,40],5];
c2=And@@(Function[z,Module[{e=z[[1]],u=z[[2]],n=z[[3]],rr},
  rr={res[n,u],res[n+1,u]};
  u==Ceiling[10^9(e/1000)/(1+Sqrt[1-(e/1000)^2])]&&rr[[1]]>0>=rr[[2]]&&
    Mod[rr,modulus]===Take[z,-2]]]/@rows);
c3=With[{r=rows[[1,3]]/10^6},Floor[10^9 tr[r^8]]==3835576];

(* A separate small exact matrix test uses diagonal multiplication,
   two distinct probes and ordinary powers on six individual states. *)
rate=5/8; yv={1/5,1/2,5/6};nb=Length[yv];
meanB={1/6,-1/2,1/3};meanC={1/5,1/5,-2/5};
oddA={1/3,1/4,-1/5};oddD={-1/8,-1/4,1/6};
tm=(1-rate)/(2nb) ConstantArray[1,{2nb,2nb}]+rate ArrayFlatten[
  Table[If[l==j,{{1+yv[[l]],1-yv[[l]]},{1-yv[[l]],1+yv[[l]]}}/2,ConstantArray[0,{2,2}]],{l,nb},{j,nb}]];
op[ev_,od_]:=DiagonalMatrix[Flatten[Table[{ev[[j]]+od[[j]],ev[[j]]-od[[j]]},{j,nb}]]];
z16=Tr[MatrixPower[tm,16]];
two[k_]:=Tr[op[meanB,oddA].MatrixPower[tm,2k].op[meanC,oddD].MatrixPower[tm,16-2k]]/z16;
ker[x_,k_]:=(1-x)^2(x^k+x^(6-k));
folded[k_,u_]:=Sum[meanB[[i]]meanC[[i]]ker[rate^2,k]/nb+
 oddA[[i]]oddD[[i]](u ker[(rate yv[[i]])^2,k]/nb+(1-1/nb)rate^16 ker[yv[[i]]^2,k]),{i,nb}]/z16;
tval=Table[two[k]-2two[k+1]+two[k+2],{k,0,3}];
checkCycle=tval===Table[folded[k,1],{k,0,3}] && tval=!=Table[folded[k,0],{k,0,3}] &&
  z16==1+(nb-1)rate^16+Total[(rate yv)^16] && Total[tm]==ConstantArray[1,2nb];
tests={a0,a1,b0,b1,b2,c0,c1,c2,c3,checkCycle};
result={tests,tot,usa,usb,N[Max[Flatten[Table[With[{d=num[[k]]-mu[[i,k]]},Sqrt[d.LinearSolve[co[[i,k]],d]]],{i,3},{k,4}]]],16]};
Print[result];
If[!TrueQ[And@@tests],Exit[1]];
