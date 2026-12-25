"""Reconcile replay stage totals, subsets and exact build dependencies."""
from pathlib import Path
import re,sys
assert __debug__
root=Path(__file__).resolve().parent.parent
deps={m:re.findall(r'(\w+)\.olean',s) for m,s in re.findall(r'^(\w+)\.olean: (.*)$',(root/'proof/Makefile').read_text(),re.M)}
def closure(roots):
    reached=set()
    def rec(m):
        if m in reached:return
        reached.add(m)
        for a in deps[m]:rec(a)
    for m in roots:rec(m)
    return reached
assert set(deps)==closure(['Base','Exact']) and len(deps)==220
parts=['Fine15P'+str(i) for i in range(18)]
common='ThirdBand CornerCriterion Fine15Data Fine13 Fine11 Fine9 Fine7'.split()
stages=[('core',['Base'],common)]+[(p,['Fine15Data'],[p]) for p in parts]+[('final',common+parts,['Exact'])]
path=Path(sys.argv[1]) if len(sys.argv)>1 else root/'logs/replay.txt'
lines=path.read_text()
assert not re.search('error:|panic|sorryAx|Killed',lines,re.I)
blocks=lines.split('Starting ')[1:]
assert len(blocks)==len(stages)
seen=closure(['Base']); tot=thms=0
for (identifier,start,end),block in zip(stages,blocks):
    assert block.splitlines()[0]==identifier
    split=identifier in parts[9:]
    k=(6 if identifier in parts[12:] else 3) if split else 1
    assert block.count('Stage '+identifier+' over ['+', '.join(start)+']')==k
    m=re.findall(r'Lean kernel replay passed. (\d+) declarations above Std, including (\d+) theorem declarations',block)
    assert len(m)==k
    count=sum(int(x) for x,y in m)
    if split:
        source=(root/'proof'/(identifier+'.lean')).read_text()
        keys=re.findall(r'^theorem (\w+)',source,re.M) if k==6 else ['other','low','high']
        assert re.findall(r'^Subset (\w+)',block,re.M)==keys
        labels=re.findall(r'^Selected (\S+)',block,re.M)
        assert len(labels)==len(set(labels))==count
        assert re.findall(r'^Stage total (\d+)',block,re.M)==[str(count)]*k
        source=(root/'proof'/(identifier+'.lean')).read_text()
        assert all('Fine15.'+x in labels for x in re.findall(r'^theorem (\w+)',source,re.M))
    tot+=count;thms+=sum(int(y) for x,y in m)
    assert closure(start)<=seen
    new=closure(end)-closure(start)
    assert not (new&seen)
    seen.update(new)
    print(identifier,len(new),'modules,',count,'declarations checked')
assert seen==set(deps)
print('All stages covered.',tot,'safe declarations,',thms,'theorem declarations including auxiliaries.')
