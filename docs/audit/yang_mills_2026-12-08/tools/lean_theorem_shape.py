import re,sys,os
root=sys.argv[1]; files=sys.argv[2:]
def strip_comments(s):
    out=[];i=0;depth=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): depth+=1;i+=2;continue
        if depth and s.startswith('-/',i): depth-=1;i+=2;continue
        if depth:
            if s[i]=='\n': out.append('\n')
            i+=1;continue
        if s.startswith('--',i):
            j=s.find('\n',i); i=n if j<0 else j; continue
        out.append(s[i]);i+=1
    return ''.join(out)
hdr=re.compile(r'^[ \t]*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(theorem|lemma)\s+(\S+)',re.M)
tot={'thm':0,'closed':0,'closed_dec':0,'param':0}
print('file\tthms\tclosed(no binders)\tclosed&decide/norm_num/rfl/omega\tparametric')
for f in files:
    s=strip_comments(open(os.path.join(root,f)).read())
    ms=list(hdr.finditer(s))
    c={'thm':0,'closed':0,'closed_dec':0,'param':0}
    for k,m in enumerate(ms):
        end=ms[k+1].start() if k+1<len(ms) else len(s)
        body=s[m.end():end]
        j=body.find(':=')
        sig=body[:j] if j>=0 else body
        proof=body[j+2:] if j>=0 else ''
        c['thm']+=1
        st=sig.lstrip()
        if st.startswith(':'):
            c['closed']+=1
            p=proof.strip()
            p=re.sub(r'^by\s+','',p)
            first=re.split(r'\s',p,1)[0] if p else ''
            if first in ('decide','norm_num','rfl','omega','native_decide','simp','constructor','refine','exact','⟨') or p.startswith('⟨by decide') or 'decide' in p[:80] or 'norm_num' in p[:80]:
                c['closed_dec']+=1
        else: c['param']+=1
    for kk in tot: tot[kk]+=c[kk]
    print(f"{f}\t{c['thm']}\t{c['closed']}\t{c['closed_dec']}\t{c['param']}")
print(f"TOTAL\t{tot['thm']}\t{tot['closed']}\t{tot['closed_dec']}\t{tot['param']}")
