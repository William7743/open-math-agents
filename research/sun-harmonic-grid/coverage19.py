"""Count mesh parameter pairs satisfying the argument limit in Theorem 1.2(d)."""
from math import isqrt

LOW = 250000
WIDTH = 20001
LIMIT = 750000000000000

def endpoint(j, i):
    return 10000 * j**2 + (i + 1)*j

def covered(j):
    return max(0, min(WIDTH, (LIMIT - 10000*j**2)//j))

if __name__ == '__main__':
    last = isqrt(LIMIT//10000)
    assert all(covered(j) == WIDTH for j in range(LOW, last))
    assert covered(last) == 5575 and covered(last + 1) == 0
    assert endpoint(last, 5574) <= LIMIT < endpoint(last, 5575)
    total = sum(covered(j) for j in range(LOW, last + 1))
    assert total == 477249436
    print(f'{last-LOW} complete rows, then {covered(last)} endpoints in row {last}.')
    print(f'{total} covered (j, i) pairs. First outside: ({last}, 5575), m = {endpoint(last,5575)}.')
