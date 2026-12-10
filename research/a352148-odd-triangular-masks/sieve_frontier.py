"""Locate the first quotient beyond the verified interval surviving a fixed suffix test."""
from math import isqrt
from functools import lru_cache
from ratio_audit import masks, is_mask
import json
from pathlib import Path

@lru_cache(None)
def tail_witness(res):
    if res%10 not in (0,9):return None
    for j in range(1,6):
        Q=10**j
        for x in masks(j):
            if x%10==1 and is_mask(((x+Q*res)**2+res)%100000):return (j,x)
    return None

def first_survivor(width):
    powers=[10**i for i in range(width+1)]
    ones=[(q-1)//9 for q in powers]
    def visit(prefix,left):
        lo=prefix*powers[left]
        lowroot=isqrt(lo)
        if lowroot==isqrt(lo+ones[left]):
            w=tail_witness(lowroot%100000)
            return (lowroot,lo,*w) if w and not is_mask(lowroot) else None
        return visit(prefix*10,left-1) or visit(prefix*10+1,left-1)
    return visit(0,width)

if __name__=='__main__':
    for width in range(12,33,2):
        hit=first_survivor(width)
        if hit:
            b,c,j,x=hit
            assert is_mask(c) and b==isqrt(c) and not is_mask(b) and is_mask(x)
            U=((x+10**j*b)**2+b)%100000
            assert is_mask(U)
            result=dict(leading_mask=c,b=b,j=j,x=x,last_five=U)
            print(result,flush=True)
            Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
            break
