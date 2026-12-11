from palette_sample import *
def match(blocks,pairs,perm):
    allowed=[]
    for b in blocks:
        forbidden={sum(perm[v] for v in pair)%N for pair in pairs if set(b).intersection(pair)}
        allowed.append(sorted(set(V)-forbidden))
    owner={}
    def go(i,seen):
        for c in allowed[i]:
            if c in seen:continue
            seen.add(c)
            if c not in owner or go(owner[c],seen):
                owner[c]=i
                return True
        return False
    if all(go(i,set()) for i in range(len(blocks))):
        colors=[-1]*len(blocks)
        for c,i in owner.items():colors[i]=c
        verify(blocks,pairs,perm,colors)
        assert len(set(colors))==len(blocks)
        return colors
def main():
    result=[]
    for idx,(name,blocks) in enumerate(cases()):
        if len(blocks)>13:continue
        rng=Random(SEED+idx)
        pairs=complete(blocks)
        perm=list(V)
        for attempt in range(1,2001):
            colors=match(blocks,pairs,perm)
            if colors is not None:break
            rng.shuffle(perm)
        print(name,attempt,colors is not None)
        result.append(dict(name=name,blocks=blocks,permutation=perm,colors=colors,attempts=attempt))
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
if __name__=='__main__':main()
