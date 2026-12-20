"""Exact counts for code spaces with closed cyclic intervals removed."""
from functools import lru_cache
from math import comb
import csv
from pathlib import Path

def quotient(a,b):
    q,r=divmod(a,b)
    if r or q<0: raise ArithmeticError((a,b))
    return q

def C(k):
    return quotient(comb(2*k,k),k+1)

@lru_cache(None)
def gaps(k,j):
    """[z^j] (sum C(i)^2 z^i)^k. One factor per gap after a core level."""
    if not j: return 1
    if not k: return 0
    return sum(C(i)**2*gaps(k-1,j-i) for i in range(j+1))

def raw(m,par,N,separate):
    # par remains the original width modulo two, independent of N.
    u,v=N-m*par, N-m*(2-par)
    if min(u,v)<0 or N<2*m or u%2 or v%2: return 0
    a,b=u//2,v//2
    if not separate:
        masks=comb(N,m)*comb(N-m,m)
    elif par: # last levels first, then choose starts on distinct A arcs
        masks=comb(N,m)*comb(a,m)*(2**m)
    else: # all 2m endpoints must lie on distinct A arcs
        masks=comb(a,2*m)*(2**(2*m))*comb(2*m,m)
    return masks*C(a)*C(b)

@lru_cache(None)
def rooted(m,par,N,separate):
    """Count with position 0 in the first endpoint set, omitting stamp order."""
    total=quotient(m*raw(m,par,N,separate),N)
    for j in range(1,(N-2*m)//2+1):
        k=N-2*j
        total-=rooted(m,par,k,separate)*gaps(k,j)
    if total<0: raise ArithmeticError((m,par,N,separate))
    return total

def counts(m,n):
    N=m*n
    raw_at=lambda j: raw(m,n%2,N-2*j,False)
    peaks=sum((-1)**j*comb(N-j,j)*raw_at(j) for j in range((N-2*m)//2+1))
    core=quotient(N*rooted(m,n%2,N,False),m)
    both=quotient(N*rooted(m,n%2,N,n>=3),m)
    # Only now forget the endpoint colours when n is even and orient each path.
    oriented=both if n%2 else quotient(both,comb(2*m,m))*(2**m)
    if not 0<oriented<=both<=core<=peaks<=raw_at(0): raise ArithmeticError((m,n))
    return raw_at(0),peaks,core,both,oriented

def main():
    folder=Path(__file__).resolve().parent
    stamps={3:6,4:16,5:50,6:144,7:462}
    rows=set()
    print('m','n','PR622','adjacent_peaks','cyclic_intervals','separated','combined','PR622_over_combined','peaks_over_combined',sep='\t')
    with (folder/'pr622.tsv').open() as f:
        for line in csv.DictReader(f,delimiter='\t'):
            m,n,previous=map(int,line.values())
            basic,peaks,core,both,oriented=[stamps[m]*a for a in counts(m,n)]
            if basic!=previous or oriented>=peaks: raise ArithmeticError((m,n))
            rows.add((m,n))
            print(m,n,previous,peaks,core,both,oriented,format(basic/oriented,'.6f'),format(peaks/oriented,'.6f'),sep='\t')
    if len(rows)!=38: raise ArithmeticError(len(rows))
if __name__=='__main__': main()
