"""Cross-check public ranks against the fixed Z10 reference data using Python integers."""
from pathlib import Path
import json
import sys

def need(ok):
    if not ok:
        raise ValueError('public vector or field mismatch')

def width(n):
    return ((n-1).bit_length()+7)//8

def number(buf,limit,short):
    value=int.from_bytes(buf,'little')
    w=width(limit)
    need(value<limit and len(buf)==w-int(short and value<256**(w-1)))
    return value

def point_number(u,p):
    def asint(s):
        return int.from_bytes(bytes.fromhex(s),'little')
    need([asint(c) for c in u[0]]==[1,0])
    digits=[asint(c) for pair in u[1:4] for c in pair]
    need(len(digits)==6 and all(0<=a<p for a in digits))
    return sum(a*p**i for i,a in enumerate(digits))

kat=Path(sys.argv[1])
vectors=json.loads(Path(sys.argv[2]).read_text())
got={}
for line in kat.read_text().splitlines():
    marker,key,mode,msg,pk,sig=line.split()
    need(marker=='KAT' and key in ('P130_C11','P194_C19') and mode in ('fixed','compact'))
    need((key,mode) not in got)
    v=vectors[key]
    p=int(v['p_hex'],16)
    need(bytes.fromhex(msg)==v['msg_utf8'].encode())
    short=mode=='compact'
    pk=bytes.fromhex(pk)
    sig=bytes.fromhex(sig)
    full=128*p**6
    pt=number(pk,full,short)
    tpk,rpk=divmod(pt,p**6)
    need(rpk==point_number(v['u_pk'],p))
    e=v['e_ver_base']+(sig[0]&1)
    need(e==v['e_ver'])
    m=252*2**(9*(e-1))
    c=9*8**42
    n=number(sig,full*m*c*2,short)
    q,ch=divmod(n//2,c)
    aux,vm=divmod(q,m)
    ta,ra=divmod(aux,p**6)
    need(ra in [point_number(a['u_auxp'],p) for a in v['aux_candidates']])
    expect=0
    for d in v['dual_ch']:
        expect=8*expect+d
    need(ch==expect)
    got[key,mode]=(pt,n)
    print(f'{key} {mode} e={e} pk={len(pk)} sig={len(sig)} pk_tag={tpk} aux_tag={ta} msg=ok point_digits=ok dual_ch=ok')
for key in ('P130_C11','P194_C19'):
    need(got[key,'fixed']==got[key,'compact'])
print('All four public transcripts agree with the Z10 message, point digits and 43 challenge steps. Fixed and compact ranks agree.')
