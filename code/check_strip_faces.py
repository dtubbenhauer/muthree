"""Trace bounded faces in the raw finite strip from its elementary Y,H,cup word.

Use --cycles K to print the cyclic vertex labels of every bounded face of
member K. The leftmost entry of the frontier is slot zero.
"""
import argparse
from collections import Counter
from check_strip import PREFIX, MIDDLE, TAIL


def strip(k):
    rotation, partner, vertex, labels = [], [], [], []
    frontier = []

    def node(name, n):
        i = len(labels)
        labels.append(name)
        a = list(range(len(partner), len(partner) + n))
        partner.extend([-1]*n)
        rotation.append(a)
        vertex.extend([i]*n)
        return a

    def join(a,b):
        assert partner[a] == partner[b] == -1
        partner[a],partner[b] = b,a

    def apply(name, word):
        for j,token in enumerate(reversed(word.split())):
            op,i = token[0],int(token[1:])
            label = f"{name}.{j}"
            if op == "a":
                frontier[i:i] = node(label+"c",2)
            elif op == "Y":
                right,left,bottom = node(label,3)
                join(frontier[i], bottom)
                frontier[i:i+1] = [left,right]
            elif op == "H":
                a,top,bottom = node(label+"l",3)
                top2,b,bottom2 = node(label+"r",3)
                join(a,b)
                join(frontier[i],bottom)
                join(frontier[i+1],bottom2)
                frontier[i:i+2] = [top,top2]
            else:
                raise ValueError(op)

    apply("E",TAIL)
    for j in reversed(range(k)):
        apply(f"M{j}",MIDDLE)
    apply("S",PREFIX)
    boundary=len(frontier)
    for h,e in zip(node("boundary",boundary),frontier):
        join(h,e)
    new=[None]*len(partner)
    for cycle in rotation:
        for a,b in zip(cycle,cycle[1:]+cycle[:1]):
            new[partner[a]]=b
    faces=[]
    total=0
    seen=set()
    for h in range(len(partner)):
        if h in seen:
            continue
        v=[]
        first=h
        while h not in seen:
            seen.add(h)
            v.append(vertex[h])
            h=new[h]
        assert h==first
        total+=1
        if len(labels)-1 not in v:
            faces.append([labels[i] for i in v if len(rotation[i])==3])
    assert len(labels)-len(partner)//2+total==2
    assert boundary==9*k+18
    assert sum(len(x)==3 for x in rotation)==25*k+30
    assert len(faces)==8*k+7 and all(len(f)==6 for f in faces)
    cnt=Counter(tuple(sorted({v.split('.')[0] for v in face})) for face in faces)
    assert cnt[("S",)]==5 and cnt[("E",)]==0
    for j in range(k):
        assert cnt[(f"M{j}",)]==6
    for a,b in zip(["S"]+[f"M{j}" for j in range(k)], [f"M{j}" for j in range(k)]+["E"]):
        assert cnt[tuple(sorted((a,b)))]==2
    return faces


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cycles",type=int)
    args=parser.parse_args()
    for k in range(11):
        strip(k)
    print("All finite-strip face counts and join counts agree for 0 <= k <= 10.")
    if args.cycles is not None:
        for face in strip(args.cycles):
            print(*face)
