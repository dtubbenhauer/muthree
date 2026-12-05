"""Compute Lusztig multisegments and two flags for the first flower.

Initial all-positive word and on-boundary forks are from Figure 7, Section 5A
and the six arcs. A cut rotation is ordinary promotion before rejoining pairs.
A box j in row i counts the interval [i,j-1] for the equioriented PBW word
(Kwon, Proposition 5.1). Rank-two tropical braid transformations put this
datum in a word adapted to the sink r. No KL or parity-sheaf calculation is
used in generating these labels.
"""
from bisect import bisect_right
from itertools import accumulate


def tableau(word):
    columns = [[i for i, c in enumerate(word, 1) if c == col] for col in "ABC"]
    return [list(row) for row in zip(*columns)]


def rotate_one(table):
    """Promotion of a standard rectangle, moving the first boundary leg last."""
    out = [row.copy() for row in table]
    i = j = 0
    last_row = len(out) - 1
    last_col = len(out[0]) - 1
    while i < last_row or j < last_col:
        if i == last_row or (j < last_col and out[i][j + 1] < out[i + 1][j]):
            out[i][j] = out[i][j + 1]
            j += 1
        else:
            out[i][j] = out[i + 1][j]
            i += 1
    out[i][j] = len(out) * len(out[0]) + 1
    return [[v - 1 for v in row] for row in out]


def collapse(table, labels):
    slots = [j for j, k in enumerate(labels, 1) for _ in range(k)]
    result = [[slots[t-1] for t in row] for row in table]
    assert all(all(a <= b for a, b in zip(row, row[1:])) for row in result)
    assert all(all(a < b for a, b in zip(col, col[1:])) for col in zip(*result))
    return result


def roots(n, word):
    w = list(range(1, n + 1))
    result = []
    for s in word:
        a,b = w[s-1:s+1]
        assert a<b
        result.append((a,b))
        w[s-1:s+1] = [b,a]
    assert w == list(range(n, 0, -1))
    return result


def sink_word(n, r):
    word = []
    w = list(range(1, n+1))
    # rightward[e] records orientation of the edge e -> e+1 (1 <= e < n-1).
    rightward = {e:(e<r) for e in range(1,n-1)}
    while any(a<b for a,b in zip(w,w[1:])):
        for s in range(1,n):
            if w[s-1]>=w[s] or (s>1 and not rightward[s-1]) or (s<n-1 and rightward[s]):
                continue
            word.append(s)
            w[s-1],w[s] = w[s],w[s-1]
            for e in [s-1,s]:
                if e in rightward:
                    rightward[e] = not rightward[e]
            break
        else:
            raise ValueError("sink word terminated before the longest element")
    roots(n,word)
    return word


def convert(source, values, target):
    """Match the target letter by letter using Coxeter moves and their tropicalizations."""
    word = list(source)
    data = list(values)
    def expose(pos, k):
        i = word[pos]
        if i == k:
            return
        expose(pos+1, k)
        if abs(i-k)>1:
            word[pos:pos+2] = [k,i]
            data[pos],data[pos+1] = data[pos+1],data[pos]
        else:
            expose(pos+2, i)
            assert word[pos:pos+3] == [i,k,i]
            a,b,c = data[pos:pos+3]
            low = min(a,c)
            word[pos:pos+3] = [k,i,k]
            data[pos:pos+3] = [b+c-low, low, a+b-low]
    for pos,k in enumerate(target):
        expose(pos,k)
    assert word == target
    return data


def sink_data(table, n):
    r = len(table)
    initial = [s for t in range(1,n) for s in range(t,0,-1)]
    source_data = [table[i-1].count(j) if i<=r else 0 for i,j in roots(n,initial)]
    target = sink_word(n,r)
    data = convert(initial,source_data,target)
    assert convert(target,data,initial)==source_data
    entries = [(root, k) for root,k in zip(roots(n,target), data) if k]
    assert all(i<=r<j for (i,j),k in entries)
    return [tuple(next((k for root,k in entries if root==(i,j)),0)
                  for j in range(n,r,-1)) for i in range(1,r+1)]


def longest(matrix):
    """Maximal permutation for relative position, rows fixed flag, columns moving flag."""
    row_sums=[sum(row) for row in matrix]
    starts=list(accumulate([0]+row_sums[:-1]))
    ends=list(accumulate(row_sums))
    values=[list(range(x+1,y+1))[::-1] for x,y in zip(starts,ends)]
    w=[]
    for col in zip(*matrix):
        block=[]
        for row,k in enumerate(col):
            block.extend(values[row][:k])
            del values[row][:k]
        w.extend(sorted(block,reverse=True))
    assert sorted(w)==list(range(1,1+sum(row_sums)))
    return w


def ranks(w,i,j):
    return sum(x<=j for x in w[:i])


def standardize_rows(rows):
    """Row-strict arrays with repetitions are standardized from top to bottom."""
    entries = sorted((x, i, j) for i,row in enumerate(rows) for j,x in enumerate(row))
    out = [[0 for _ in row] for row in rows]
    for label,(_,i,j) in enumerate(entries,1):
        out[i][j] = label
    return out


def tableaux_from_columns(table, slots):
    """Kwon's rectangular formula, after rotation, transpose and standardization."""
    r = len(table)
    low = set(range(1,r+1))
    left, right = [], []
    for col in reversed(list(zip(*table))):
        missing = sorted(low.difference(col))
        reflected = sorted(slots+1-j for j in col if j>r)
        assert len(missing)==len(reflected)
        if missing:
            left.append(missing)
            right.append(reflected)
    return standardize_rows(left), standardize_rows(right)


def row_insertion(word):
    """Ordinary Schensted insertion of a permutation, recording both tableaux."""
    P,Q = [],[]
    for k,letter in enumerate(word,1):
        for i,row in enumerate(P):
            j = bisect_right(row,letter)
            if j==len(row):
                row.append(letter)
                Q[i].append(k)
                break
            row[j],letter = letter,row[j]
        else:
            P.append([letter])
            Q.append([k])
    return P,Q


def length(w):
    return sum(a>b for i,a in enumerate(w) for b in w[i+1:])


def outputs(cut):
    sign=[1,2,2,1]*3
    shift=sum(sign[:cut])
    labels=sign[cut:]+sign[:cut]
    answer=[]
    for title,word in [('W','AABABBAACACCBBCBCC'),('R','ABC'*6)]:
        T=tableau(word)
        for _ in range(shift):
            T=rotate_one(T)
        T=collapse(T,labels)
        matrix=sink_data(T,12)
        w=longest(matrix)
        assert row_insertion(w)==tableaux_from_columns(T,12)
        answer.append((title,T,matrix,w))
    assert len(answer[0][-1])==18-sum(labels[:6])
    high,low = answer[0][-1],answer[1][-1]
    assert all(ranks(high,i,j)<=ranks(low,i,j) for i in range(1,len(high)+1)
               for j in range(1,len(high)+1))
    if cut == 1:
        assert high==[4,6,7,1,8,2,3,5] and length(high)==14
        assert low==[1,4,3,2,7,6,5,8] and length(low)==6
        assert [sum(row) for row in answer[0][2]]==[1,1,2,2,1,1]
        assert [sum(col) for col in zip(*answer[0][2])]==[1,1,2,2,1,1]
    return answer


if __name__=='__main__':
    for cut in (0,1):
        print('Moving the first',cut,'signed boundary legs to the end.')
        for title,T,M,w in outputs(cut):
            print(title,'tableau',T, 'matrix',M, 'permutation', ''.join(map(str,w)),
                  'RS tableaux',row_insertion(w),sep='\n')
