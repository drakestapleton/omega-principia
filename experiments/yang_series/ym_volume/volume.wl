(* Run from the directory containing volume.txt. Independent rational search and two displaced-row controls. *)
With[{result=Module[{constant,realRate,lo,hi,valid,rows,observed,paths,threshold,verify,correct,x,series,a,b,r,s,t},
 constant=3^4*36^3*16*4608*Exp[6];
 realRate[b_]:=(b/(3*(1+b)))^4/(36^3*Exp[4])*(1/(4*(1+b)))^2/(4608*Exp[2]);
 lo=693147180;hi=693147182;
 rows=ReadList["volume.txt",Number];
 If[Length[rows]!=2040 || !VectorQ[rows,IntegerQ],Return[$Failed]];
 rows=Partition[rows,5];
 paths=Join[Flatten[Table[{0,b,1,h},{b,1,24},{h,1,16}],1],Flatten[Table[{{1,0,1,2^i},{1,0,8,2^i},{1,72,12,2^i}},{i,0,7}],1]];
 x[p_,b_,q_,h_,m_]:=With[{z=(p*m+b)/q},2^(3*m-1)*(z^4/(2^47*(1+z)^6))^(2*h)];
 verify[{p_,b_,q_,h_,m_}]:=m>16*h && x[p,b,q,h,m-1]<lo/10^9 && x[p,b,q,h,m]>hi/10^9;
 valid=And@@(verify/@rows);
 threshold[p_,b_,q_,h_]:=Module[{l=16*h,r=8192,k},While[r>l+1,k=Floor[(l+r)/2];If[x[p,b,q,h,k]>hi/10^9,r=k,l=k]];r];
 observed=Map[Apply[threshold],paths];
 series=Sum[2/((2 j+1)3^(2 j+1)),{j,0,15}];
 correct=Resolve[ForAll[{r,s},Implies[r>=0 && s>=3/4,(5*r^2/12+s/12)/9>=1/144]],Reals];
 {N[Log[2,constant],17], FullSimplify[constant realRate[b]==b^4/(1+b)^6,b>0],correct,
 FullSimplify[Cos[2t+a]-2Cos[t]Cos[t+a]+(2Cos[t]-1)Cos[a]+(2-2Cos[t])Cos[a]],Length[rows],
 Take[rows,All,4]==paths,valid,observed==Last/@rows,
 lo/10^9<series<series+9/(4*33*3^33)<(hi/10^9)/(1+2^-94),verify[{0,6,1,4,142}],verify[{0,6,1,4,144}],Last[rows]}]},
 Print[result];
 If[!ListQ[result] || Rest[result]=!={True,True,0,408,True,True,True,True,False,False,{1,72,12,128,5526}},Exit[1]]]
