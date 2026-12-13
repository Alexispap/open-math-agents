"""Cross-check terminal observations with point.py's unmodified complex evaluator."""
from experiment import Fast, input_array, point, span
from pressure import waves
import csv
from fractions import Fraction
from collections import Counter

def rows(path):
    with open(path) as f:
        yield from csv.DictReader(f)

def family():
    for r in rows('seeds.csv'):
        a=list(map(int,r['waves'].split()))
        v=tuple(tuple(a[j:j+6]) for j in range(0,len(a),6))
        assert span([x[:3] for x in v])
        assert r['family']=='pressure' or span([x[3:] for x in v])
        assert r['family']!='pressure' or all(x[3]==0 for x in v)
        assert r['family']=='open' or int(r['initial'])==0
        assert sum(abs(y) for x in v for y in x[3:])==48
        assert len({x[:3] for x in v})==len(v)
        yield int(r['id']),(int(r['mask']),v)

def check():
    seeds=dict(family())
    assert len(seeds)==12288 and len(set(seeds.values()))==12288
    calc=Fast()
    checks=0
    for filename in ('trials.csv','pressure.csv','dyadic.csv'):
        grids=Counter()
        for row in rows(filename):
            A,L,n=map(int,(row['A'],row['L'],row['N']))
            grids[n]+=1
            assert row['cap_hit']=='0' and row['evaluator']=='cpp'
            assert point.width(n)==int(row['K']) and int(row['denominator'])==n**3
            if 'id' in row:
                i=int(row['id'])
                mask,v=seeds[i]
                match=(i in (166,7785,8671) and n<=216) or (n==343 and i==166)
                match|=i in (0,99,3977,4566,6107,7323,8966,9175,11422) and n==125
                label=str(i)
            else:
                mask=2
                b,c,d=map(int,(row['b'],row['c'],row['d']))
                v=waves(b,c,d)
                match=(L,b,c,d) in ((19,24,12,12),(152,184,96,104)) and n<=125
                label=f'{L}/{b}/{c}/{d}'
            if not match:continue
            expected=Fraction(int(row['numerator']),int(row['denominator']))
            w,q,_,_,cap,_=calc(n,L,A,mask,v)
            assert not cap and Fraction(w,q)==expected
            actual=point.point(n,L,A,input_array(n,mask,v))
            assert expected==actual, (row,actual)
            checks+=1
            print('match',filename,label,n,actual,flush=True)
        print(filename,sum(grids.values()),sorted(grids.items()),flush=True)
    calc.close()
    print(checks,'exact comparisons passed')
if __name__=='__main__':check()
