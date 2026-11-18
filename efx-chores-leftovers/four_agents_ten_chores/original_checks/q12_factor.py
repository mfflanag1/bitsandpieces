"""Compute the minimum worst EFX ratio on the labelled ten-chore instance."""
import json
from fractions import Fraction
from pathlib import Path
import numpy as np

work=Path(__file__).resolve().parent
rows=np.array(json.loads((work/"g1/small-control/candidate.json").read_text())["costs"])
n,m=rows.shape
subset_bits=(np.arange(1<<m)[:,None] >> np.arange(m)) & 1
values=subset_bits @ rows.T
trim=values-np.where(subset_bits[:,:,None],rows.T[None,:,:],max(rows.flatten())+1).min(axis=1)
total=n**m
winner=None
witness_count=0
first=None
for base in range(0,total,1<<15):
    codes=np.arange(base,min(base+(1<<15),total))
    owners=(codes[:,None]>>(2*np.arange(m))) & 3
    bundles=np.column_stack([(owners==i) @ (1<<np.arange(m)) for i in range(n)])
    keep=(bundles!=0).all(axis=1)
    bundles,owners=bundles[keep],owners[keep]
    # Including the own bundle among the comparison options cannot increase
    # any worst ratio above one, since the cost of the removed chore is positive.
    numer=np.ones(len(bundles),dtype=np.int64)
    denom=numer.copy()
    for i in range(n):
        a=trim[bundles[:,i],i]
        b=values[bundles,i].min(axis=1)
        greater=a*denom>numer*b
        numer[greater],denom[greater]=a[greater],b[greater]
    # All rationals are reduced and compared exactly, including ties.
    pairs=np.unique(np.column_stack((numer,denom)),axis=0)
    batch=min(Fraction(int(a),int(b)) for a,b in pairs)
    if winner is None or batch<winner:
        winner=batch;witness_count=0;first=None
    if winner==batch:
        hits=numer*winner.denominator==denom*winner.numerator
        witness_count+=int(hits.sum())
        if first is None:
            first=owners[hits][0].tolist()
print(json.dumps({"labelled_allocations":total,"optimum":str(winner),
                  "labelled_optima":witness_count,"first_owners":first},indent=2))
