import random
import re
import subprocess

random.seed(5323)
for lo, hi, dlo, dhi in [(-30, 28, 1, 35), (-32, -3, 4, 35), (3, 32, 4, 35), (74990000, 75000000, 1, 100), (-75000100, -74990000, 1, 100)]:
    targets = [5323, 8782] + [random.randint(-200000, 200000) for _ in range(300)]
    args = [str(x) for x in [lo, hi, dlo, dhi] + targets]
    base = subprocess.check_output(["./search-wide.exe"] + args).decode()
    fast = subprocess.check_output(["./search-fast.exe"] + args).decode()
    clean = lambda s: re.sub(r" seconds=\S+", "", s).splitlines()
    for i, (b, f) in enumerate(zip(clean(base), clean(fast))):
        if b != f:
            print(i, b, f)
    assert clean(base) == clean(fast), [lo, hi, dlo, dhi]
print("int128 baseline and finite-difference search match on 1,510 cases")


# Independently enumerate P(a) + P(b) + P(c) with the original formula.
# For this rectangle, |12(z-P(c))| <= 12*(2000+1015) < 3*200**2.
def p(n):
    return sum(k*k for k in range(1, n+1)) if n >= 0 else -p(-n-1)

for lo, hi, dlo, dhi in [(-15, 14, 1, 12), (-10, -2, 3, 10), (2, 11, 3, 10)]:
    values = set()
    for c in range(lo, hi + 1):
        if dlo == 1:
            values.add(p(c))
        for d0 in range(dlo, dhi + 1):
            for d in (d0, -d0):
                for v in range(1 - (d & 1), 200, 2):
                    a = (d + v - 1) // 2
                    b = (d - v - 1) // 2
                    values.add(p(a) + p(b) + p(c))
    targets = list(range(-2000, 2001, 7))
    args = [str(x) for x in [lo, hi, dlo, dhi] + targets]
    lines = subprocess.check_output(["./search-fast.exe"] + args).decode().splitlines()
    assert len(lines) == len(targets)
    for z, line in zip(targets, lines):
        fields = line.split()
        assert (fields[0] == "HIT") == (z in values), [z, line]
        if fields[0] == "HIT":
            a, b, c = map(int, fields[2:5])
            assert p(a) + p(b) + p(c) == z
            assert lo <= c <= hi
            assert dlo <= abs(a+b+1) <= dhi or (dlo == 1 and a+b+1 == 0)
print("independent Python sum-of-squares enumeration agrees on 1,716 cases")
