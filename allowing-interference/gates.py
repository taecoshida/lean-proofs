print('''import Base
namespace N
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000''')
for s in range(2):
 for d in range(2):
  E=[(2*i,2*i+1) for i in range(11)]
  if s:E[:4]=E[2:4]+E[:2]
  val={E[0]:(1,0),E[1]:(0,1)}
  gates=[]
  def v(i,j,k,p,t):
   gates.insert(0,'⟨%d,%d,%d,%s⟩'%(*sorted([i,j,k]),tuple(sorted(p))))
   assert p not in val
   val[p]=t
  def add(a,b,o,u):
   p,q=a;i,j=b;c,r=o;w=u+1
   v(c,p,q,(c,q),val[a])
   v(c,q,u,(c,u),val[a])
   v(i,j,r,(i,r),val[b])
   v(i,w,r,(w,r),val[b])
   v(u,w,r,(u,r),val[b])
   v(c,u,r,o,tuple(x+y for x,y in zip(val[a],val[b])))
  for t,(i,j) in enumerate([(0,4),(4,5),(5,2),(1,6),(6,7),(7,8),(8,9),(9,10)]):
   add(E[i],E[i],E[j],22+t*2)
  if d:add(E[10],E[0],E[3],38)
  else:
   p,q=E[10];c,r=E[3]
   v(c,p,q,(c,q),val[E[10]])
   v(c,q,r,(c,r),val[E[10]])
  a,b=E[0];c,r=E[1]
  v(a,b,r,(a,r),(1,0))
  S,D=str(bool(s)).lower(),str(bool(d)).lower()
  k=str(s)+str(d)
  z=[(tuple(sorted((i,j))),(a,b) if i<j else (-a,-b)) for (i,j),(a,b) in val.items()]
  print('def z'+k+' : List (Edge × Pair) := '+str(z))
  print('def l'+k+' : List Gate := ['+','.join(gates)+']')
  print(f'''theorem hv{k} : z{k}.all (fun w => decide (w.1.1 < w.1.2 ∧ (w.1 = pr {S} false ∨ w.1 = pr {S} true ∨ w.1 ∈ l{k}.map Gate.p))) = true := by decide +kernel
def T{k} : Table {S} {D} where
  f := tab z{k}
  l := l{k}
  checked := by decide +kernel
  covered := by
    intro e h
    rcases (cover _ _ hv{k} e h).2 with v|v|v
    · exact Or.inl v
    · exact Or.inr (Or.inl v)
    · exact Or.inr (Or.inr (Or.inr v))
  ordered := fun e h => (cover _ _ hv{k} e h).1
  input := by decide +kernel
  output := by decide +kernel
  copy := by decide +kernel
  off := by decide +kernel
  kill := by decide +kernel''')
print('''def table : (s d : Bool) → Table s d
| false,false => T00
| false,true => T01
| true,false => T10
| true,true => T11
#print axioms table
end N''')
