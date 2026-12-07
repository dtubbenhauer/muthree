"""Enumerate the bounded walks supplementing the roundings in Section 7C."""
from collections import Counter
from itertools import product
from math import prod
from check_charge import charge


def walks(length, cap):
    def go(prefix, level, left):
        if left==0:
            if level==0:
                yield prefix
            return
        for d in (-1,1):
            height=level+d
            if abs(height)<=min(cap,left-1):
                yield from go(prefix+(d,),height,left-1)
    return list(go((),0,length))


def row_shapes(m, choices):
    n=2*m+1
    variable=iter(choices)
    for i in range(1,n+1):
        row=[n+i-2*j-2 for j in range(1,i+1)]
        if i>=2:
            row[0]-=2
            row[-1]+=2
        if i==2:
            row=[2*(m-1)]*2
        elif i%2==0:
            delta=(1,-1)+next(variable)+(1,-1)
            row=[x+y for x,y in zip(row,delta)]
        assert all(x%2==0 for x in row)
        yield [x//2 for x in row]


def run(m,cap):
    n=2*m+1
    choices=[walks(i-4,cap) for i in range(4,n+1,2)]
    count=prod(map(len,choices))
    measured=Counter()
    max_wrap=0
    for selection in product(*choices):
        previous=[]
        rows=[[] for _ in range(n)]
        for i,shape in enumerate(row_shapes(m,selection),1):
            assert all(shape[j]>=x>=shape[j+1] for j,x in enumerate(previous))
            assert sum(shape)-sum(previous)==m-1
            for j,(x,y) in enumerate(zip(shape,previous+[0])):
                rows[j].extend([i]*(x-y))
            previous=shape
        word=[v for row in rows[::-1] for v in row]
        ch=charge(word,n)
        wraps=[]
        for i in range(1,n):
            a=sum((r.count(i) for r in rows),0)
            assert a==m-1
            old=up=deficit=0
            for row in rows:
                up+=row.count(i+1)
                deficit=max(deficit,up-old)
                old+=row.count(i)
            wraps.append(deficit)
        assert ch==sum(k*(n-i) for i,k in enumerate(wraps,1))
        max_wrap=max(max_wrap,max(wraps))
        measured[ch]+=1
    assert sum(measured.values())==count and max_wrap<=cap
    if cap==2:
        assert count==2**(m-2)*3**((m-2)*(m-3)//2)
    print(f"m={m}, h={cap}: {count} tableaux, largest charge {max(measured)}, largest wrap {max_wrap}")


if __name__=="__main__":
    for cap in (1,2,3):
        for m in (2,3,4,5,6):
            run(m,cap)
