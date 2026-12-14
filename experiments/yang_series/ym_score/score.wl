(* Independent arithmetic verification of the score estimates.
   Wolfram Language. Evaluate in a fresh kernel. The last result must be True. *)
Module[{s,a,pay,num,den,price,residue,cell,bad,der,x,y,ix,b,v,diff,scale,
        windows,pade,checks,slack,roots,rows,digest},
s={{800000000,-28039575,-2175678830,-4047051073,-223516597,3496198367,2237502},{1040000000,543439238,-1287270802,-4644235970,-2821191576,2094641122,1644496},{1220000000,895050502,-631206214,-3589647895,-2945464036,391137736,1283656}}/10^9;
a={0,9/20,13/20,1}; pay[row_,u_]:=Rest[row].{1,0,u/2,(3u-1)/8,3u^2/4,7485621/8192*u^2+48741/8192*u*(1-u)};
num[l_]:=Sum[Binomial[17-k,17-l] 23^k 10^(9-k) 9!/k! x^k,{k,0,l}];den[l_]:=num[17-l]/.x->-x;price[r_]:=Rest[r].{1,x,x^2,x^3,x^4,x^14}; residue[r_,l_]:=Expand[10^9*(price[r] den[l]-num[l] ((x-First[r])^2-484/625))];cell[p_,i_,d_]:=With[{n=Exponent[p,x]+1},Min[CoefficientList[Expand[Numerator[Together[(1+y)^n 8^n (p/.x->(i+(i+1)y)/(d+d y))]]],y]]];
bad[p_,d_]:=Select[Range[-3d/2,3d],cell[p,#,d]<0&];
der[l_]:=Expand[D[num[l],x]den[l]-num[l]*D[den[l],x]-23/10 num[l]*den[l]];

windows = Table[And @@ (# < 0 & /@ {pay[s[[j]],a[[j]]],pay[s[[j]],a[[j+1]]]}) &&
                Coefficient[pay[s[[j]], x],x,2] >= 0,{j,3}];
pade = Table[der[l] === (-1)^l 29197358189057234567703321 x^17 &&
               bad[den[l]-1,8] === {} &&
               And @@ (bad[residue[#,l],8] === {} & /@ s), {l,8,9}];
scale=10^6; ix=Range[0,5452]; a=96080000+14 ix; b=752480-138 ix;
roots=N[scale a/(a+b+Sqrt[b (2 a+b)]),50];
v=Ceiling[roots];
diff[q_]:=2 b q scale-a (scale-q)^2;
slack={Min[diff[v]],Max[diff[v-1]]};
rows=Join[{Length[v]},v,{Total[v],Range[Length[v]].v}];
digest=Hash[StringRiffle[ToString /@ rows,"\n"]<>"\n","SHA256","HexString"];
checks={And @@ windows,And @@ pade,Min[b]>0,752480-138*5453==-34,
  Min[Differences[v]]==10,Min[v]>=800000,Max[v]<scale,
  slack=={807635072,-1002749000},
  digest=="3001a7a81e8235a5015af6dddbb7c6ad3088309c6982d84713297a3f8f60e10c",
  115/100+4703/8625000==9923453/8625000};
And @@ checks
]
