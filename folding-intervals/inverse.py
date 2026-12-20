"""Recompute the two circular counts by inverse series, independently of cores.py.

Use integer factorials, an exact power-series identity and no recursion
over core lengths. With a path-colour choice at even width, count unions
directly and multiply by 2**m, without dividing the final answer.
"""
import csv
from math import factorial as fac
from pathlib import Path

def div(x,y):
    q,r=divmod(x,y)
    if r: raise ArithmeticError((x,y))
    return q

def cat(a):
    return div(fac(2*a),fac(a)*fac(a+1))

def inverse_coefficients(N,q):
    # logarithmic derivative of D(z)^(-N)
    v=[1]
    for j in range(1,q+1):
        v.append(div(-sum((j+(N-1)*i)*cat(i)**2*v[j-i]
                          for i in range(1,j+1)),j))
    return v

def check(m,n,stamp):
    N=m*n
    v=inverse_coefficients(N,(N-2*m)//2)
    total=unlabelled=0
    for j,x in enumerate(v):
        L=N-2*j
        a=m*(n//2)-j
        b=m*((n-1)//2)-j
        w=x*cat(a)*cat(b)
        unrestricted=div(fac(L),fac(m)**2*fac(L-2*m))
        total+=w*unrestricted
        if n%2:
            # m end slots, then m different A arcs each with two choices
            choices=div(fac(L)*fac(a)*2**m,fac(L-m)*fac(a-m)*fac(m)**2) if a>=m else 0
        elif n==2:
            choices=1
        else:
            choices=div(fac(a)*2**(2*m),fac(2*m)*fac(a-2*m)) if a>=2*m else 0
        unlabelled+=w*choices
    colours=1 if n%2 else div(fac(2*m),fac(m)**2)
    directions=1 if n%2 else 2**m
    return (stamp*total,stamp*unlabelled*colours,stamp*unlabelled*directions)

def main():
    folder=Path(__file__).resolve().parent
    found=set()
    with (folder/'cores.tsv').open() as f:
        for row in csv.DictReader(f,delimiter='\t'):
            m,n=map(int,(row['m'],row['n']))
            expected=tuple(int(row[k]) for k in ['cyclic_intervals','separated','combined'])
            computed=check(m,n,(1,1,2,6,16,50,144,462)[m])
            if expected!=computed: raise ArithmeticError((m,n,expected,computed))
            found.add((m,n))
    if len(found)!=38: raise ArithmeticError('wrong count')
    print('PASS. All 38 triples agree with inverse-series extraction.')
if __name__=='__main__': main()
