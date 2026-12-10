"""Reproduce the crossing indices with exact fractions and a prime sieve."""
from fractions import Fraction
from math import isqrt

def primes_through(limit):
    sieve=bytearray([1])*(limit+1)
    sieve[:2]=b'\x00\x00'
    for p in range(2,isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes((limit-p*p)//p+1)
    return [p for p in range(3,limit+1,2) if sieve[p]]

def first_crossing(threshold, omitted, primes):
    partial=Fraction(1)
    count=0
    for p in primes:
        if p == omitted:
            continue
        count+=1
        updated=partial*Fraction(p,p-1)
        if updated >= threshold:
            assert partial < threshold < updated
            return p,count
        partial=updated
    raise ValueError("prime sieve ended before the crossing")

if __name__=='__main__':
    primes=primes_through(9479)
    for goal,omit,expected in [(3,3,(149,33)),(5,5,(1087,179)),(7,None,(2549,372)),(7,7,(9479,1173))]:
        result=first_crossing(goal,omit,primes)
        assert result==expected
        print(f"threshold {goal}, omitted {omit}: first prime {result[0]}, count {result[1]}")
