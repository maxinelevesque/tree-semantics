#!/usr/bin/env python3
"""Numbers behind the tables in docs/source/after-the-report.md, section 4.

Counts the values of an arity-k calculus (plane trees whose nodes have fewer
than k children) by number of nodes, computes the exponential growth rate and
the bits of information per node, and tabulates the fanout tradeoffs:
lookup depth, inclusion-proof size, path-copy cost, the pointer copies needed
to fill one node by successive applications, and the minimum number of rules.

Run:  python3 arity.py
"""
import math
# values of an arity-k calculus: plane trees whose nodes have 0..k-1 children.
def counts(k, N):
    # T[n] = number of such trees with n nodes
    T=[0]*(N+1)
    # F[j][m] = number of ordered j-tuples of trees with m nodes in total
    for n in range(1,N+1):
        # tuples of j trees with total n-1 nodes, j<k
        m=n-1
        F=[[0]*(m+1) for _ in range(k)]
        F[0][0]=1
        for j in range(1,k):
            for s in range(m+1):
                F[j][s]=sum(T[a]*F[j-1][s-a] for a in range(1,s+1))
        T[n]=sum(F[j][m] for j in range(k))
    return T
def growth(k):
    # tau solves phi(t)=t*phi'(t), growth = phi'(tau)
    phi=lambda t: sum(t**i for i in range(k))
    dphi=lambda t: sum(i*t**(i-1) for i in range(1,k))
    if k==2: return 1.0
    lo,hi=1e-9,1.0
    f=lambda t: phi(t)-t*dphi(t)
    for _ in range(200):
        mid=(lo+hi)/2
        if f(mid)>0: lo=mid
        else: hi=mid
    return dphi(lo)
print("k  first counts (n=1..9)                     growth  bits/node  ratio T60/T59")
for k in [2,3,4,5,6,8,16]:
    T=counts(k,60)
    g=growth(k)
    print(k, T[1:10], round(g,3), round(math.log2(g),3) if g>1 else 0.0, round(T[60]/T[59],3))
print("limit (all plane trees): growth 4, 2 bits/node")
print()
print("fanout b=k-1: read depth factor 1/log2(b); inclusion-proof siblings per log2 N: (b-1)/log2(b); path-copy pointers per log2 N: b/log2(b)")
for k in [3,4,5,6,9,17]:
    b=k-1
    print(k, b, round(1/math.log2(b),3), round((b-1)/math.log2(b),3), round(b/math.log2(b),3), " fill-a-node copies (immutable partial applications):", b*(b-1)//2+0, " min rules:", k+2)
