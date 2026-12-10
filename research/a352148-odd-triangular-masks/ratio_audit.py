"""Independent replay of the finite leading-block and suffix sieve."""
from itertools import product
from math import isqrt
import json
from pathlib import Path

def masks(width):
    return [int(''.join(word)) for word in product('01', repeat=width)]

def is_mask(n):
    return all(ch in '01' for ch in str(n))

def audit():
    leading=masks(12)
    roots={isqrt(c) for c in leading}
    candidates=sorted(b for b in roots if not is_mask(b) and b % 10 in (0,9))
    survivors={}
    for width in range(1,6):
        modulus=10**width
        keep=set()
        for j in range(1,width+1):
            places=10**j
            for x in masks(j):
                if x%10!=1:continue
                keep.update(b for b in candidates if is_mask(((x+places*b)**2+b)%modulus))
        survivors[width]=sorted(keep)
    assert survivors[4]==[104880,317979] and not survivors[5]
    return dict(leading_masks=len(leading),distinct_square_roots=len(roots),
                nonmask_roots_ending_zero_or_nine=candidates,survivors_by_width=survivors)
if __name__=='__main__':
    result=audit()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['leading_masks'],result['distinct_square_roots'],
          {w:len(s) for w,s in result['survivors_by_width'].items()})
