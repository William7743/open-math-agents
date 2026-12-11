from pathlib import Path
import json, math
from search61 import pair
d=Path(__file__).resolve().parent
facts={int(k):fs for k,fs in json.loads((d/'factors61.json').read_bytes()).items()}
p,q=pair(60,52363)
src=['import Mathlib','','/-! A concrete prime pair on the upper branch at t = 2. -/','','namespace UpperExample','']
for n in sorted(facts):
    fs=facts[n]
    assert math.prod(fs)==n-1
    ks=sorted(set(fs))
    a=next(a for a in range(2,1000) if pow(a,n-1,n)==1 and all(pow(a,(n-1)//k,n)!=1 for k in ks))
    prod=' * '.join(str(k)+(f' ^ {fs.count(k)}' if fs.count(k)>1 else '') for k in ks)
    src.extend(['set_option maxRecDepth 8000 in','set_option maxHeartbeats 12000000 in',
        f'theorem prime_{n} : Nat.Prime {n} := by',
        f'  apply lucas_primality _ {a} (by reduce_mod_char)',
        '  intro q hq hd',f'  rw [show {n} - 1 = {prod} by decide] at hd'])
    def tree(ks,i,proof):
        if len(ks)>1:
            return [i+f'rcases hq.dvd_mul.mp {proof} with h | h']+[' '*len(i)+'· '+x[len(i)+2:] if j==0 else x for group in (tree(ks[:-1],i+'  ','h'),tree(ks[-1:],i+'  ','h')) for j,x in enumerate(group)]
        k=ks[0]
        prime=f'prime_{k}' if k in facts else f'(by norm_num : Nat.Prime {k})'
        arg=f'(hq.dvd_of_dvd_pow {proof})' if fs.count(k)>1 else proof
        return [i+f'have e : q = {k} := ((Nat.dvd_prime {prime}).mp {arg}).resolve_left hq.ne_one',
                i+'subst q',i+'reduce_mod_char; decide']
    src+=tree(ks,'  ','hd')+['']
src+=['set_option maxRecDepth 8000 in','theorem example_pair :',
    '    let z := (2 : ℕ)^20',
    '    let x := z^3',
    '    let c : ℕ := 52363',
    '    let P := x^3+x^2+c^3+c^2-((c+1)*x+c)',
    '    let Q := (x+c)*(P+1)+1',
    '    3 ≤ c ∧ c < z ∧ c % 462 = 157 ∧ c^3+3 ≤ x+c ∧',
    '    P+(c+1)*x+c = x^3+x^2+c^3+c^2 ∧ P.Prime ∧ Q.Prime := by',
    '  intro z x c P Q',
    f'  refine ⟨by decide +revert, by decide +revert, by decide +revert, by decide +revert,',
    f'    by decide +revert, ?_, ?_⟩',
    f'  · rw [show P = {p} by decide +revert]; exact prime_{p}',
    f'  · rw [show Q = {q} by decide +revert]; exact prime_{q}','','end UpperExample','']
raw='\n'.join(src)
(d/'UpperExample.lean').write_bytes(raw.encode())
(d/'TestExample.lean').write_bytes((raw+'\n#print axioms UpperExample.example_pair\n').encode())

