"""Use the local Z7 decoder with the original Track U vectors. Does not write into BTC."""
import json, sys, pathlib, time, os, random
from point_wire import size, pack, unpack, select
root = pathlib.Path(os.environ.get("RESEARCH", "/Users/tim/Documents/GitHub/BTC/research"))
z7 = root / "humbert254_pqc_v6/track_z7_libh7_and_compression"
sys.path.insert(0,str(z7))
import compression_3param_audit as h
track=json.loads((root / "humbert254_pqc_v5/track_u_genus3_6dkani_and_higher_g/output/kani6d_vectors_p130_p192.json").read_text())
saved=json.loads((z7 / "output/compression_3param_audit_results.json").read_text())["avenue_a_tier3_verifications"]
random.seed(123)
decoder=h.H7Tier3PlaneDecompressor()
def recover_from_bytes(F, wire):
    ratios,tag=unpack(F.p,wire)
    choices,stats=decoder.decompress_3coord(F, ratios)
    return select(choices,tag),len(set(choices))
def replay(profile):
    rec=track[profile]
    p=int(rec["p_hex"],16)
    F=h.Fp2Any(p)
    for name in ("u_pk","u_auxp","u_ch_aligned"):
        raw=tuple(tuple(int.from_bytes(bytes.fromhex(c),"little") for c in pair) for pair in rec[name])
        pt=h.norm_proj8(F,raw)
        # Reuse the Z7 encoder's recorded index, then reconstruct the candidate set from scratch.
        tag=saved[profile][name]["tag_pos"]
        data=pack(p,decoder.compress_3coord(F,pt),tag)
        t0=time.perf_counter()
        actual,choices=recover_from_bytes(F,data)
        if actual!=pt:
            raise RuntimeError("mismatch")
        print(json.dumps(dict(profile=profile,point=name,p=str(p),wire=data.hex(),length=len(data),tag=tag,candidates=choices,match=True,seconds=round(time.perf_counter()-t0,3))),flush=True)
for target in sys.argv[1:] or ("P130_C11","P194_C19"):
    replay(target)
