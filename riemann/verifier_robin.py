#!/usr/bin/env python3
"""Comptes finis sur l'inégalité de Robin, sigma(n) < e^gamma n ln ln n. Bibliothèque standard seule."""
from math import log, exp
G = 0.57721566490153286
N = 200000
def place(n):
    """Place de n dans son tour de 6, de 1 à 6 : n = 6 × tours + place, le 6 gardé comme 6."""
    return n - 6*((n-1)//6)
sig = [0]*(N+1)
for d in range(1, N+1):
    for m in range(d, N+1, d): sig[m] += d
exc = [n for n in range(2, N+1) if sig[n] >= exp(G)*n*log(log(n))]
print(len(exc), exc)
assert exc == [2,3,4,5,6,8,9,10,12,16,18,20,24,30,36,48,60,72,84,120,180,240,360,720,840,2520,5040]
assert len(exc) == 27 and max(exc) == 5040
axe = [n for n in exc if place(n) == 6]
print("sur l'axe :", len(axe), "; hors de l'axe :", [n for n in exc if place(n) != 6])
assert len(axe) == 18 and all(place(n) == 6 for n in exc if n >= 24)
assert sig[5040] == 19344 and sig[5041] == 5113
print(round(exp(G)*5040*log(log(5040)), 2), round(exp(G)*5041*log(log(5041)), 2))
assert 5040 == 6*840 == 6*24*35
# records de sigma(n)/n (nombres surabondants) jusqu'à N : tous sur l'axe à partir de 6
best = 0; sa = []
for n in range(1, N+1):
    if sig[n]*1.0/n > best + 1e-15: best = sig[n]/n; sa.append(n)
print(len(sa), sa[:20])
assert all(place(n) == 6 for n in sa if n >= 6)
print("tout passe")
