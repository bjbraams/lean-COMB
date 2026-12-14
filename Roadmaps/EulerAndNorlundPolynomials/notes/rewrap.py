import sys,re
f=sys.argv[1]; targets=[int(x) for x in sys.argv[2:]]
L=open(f).read().split('\n')
def block(i):  # 0-based i
    # bullet item or paragraph
    s=i
    while s>0 and L[s].strip() and not L[s].lstrip().startswith('- ') and L[s-1].strip(): s-=1
    e=i
    while e+1<len(L) and L[e+1].strip() and not L[e+1].lstrip().startswith('- '): e+=1
    return s,e
def tokens(text):
    out=[];cur='';inc=False
    for ch in text:
        if ch=='`': inc=not inc
        if ch==' ' and not inc:
            if cur: out.append(cur); cur=''
        else: cur+=ch
    if cur: out.append(cur)
    return out
done=set()
for t in sorted(targets,reverse=True):
    s,e=block(t-1)
    if (s,e) in done: continue
    done.add((s,e))
    first=L[s]; ind=len(first)-len(first.lstrip())
    bullet=first.lstrip().startswith('- ')
    pre=' '*ind+('- ' if bullet else ''); cont=' '*ind+('  ' if bullet else '')
    text=' '.join(x.strip() for x in L[s:e+1])
    if bullet: text=text[2:] if text.startswith('- ') else text
    toks=tokens(text); lines=[]; cur=pre
    for tk in toks:
        cand=(cur+tk) if cur in (pre,cont) else cur+' '+tk
        if len(cand)>100 and cur not in (pre,cont):
            lines.append(cur); cur=cont+tk
        else: cur=cand
    lines.append(cur)
    L[s:e+1]=lines
open(f,'w').write('\n'.join(L))
