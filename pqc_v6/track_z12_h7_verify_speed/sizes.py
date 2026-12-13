"""Exact bounds. Byte ceilings are integer operations, without floating-point logs."""
import csv
import sys

def width(n):
    return ((n-1).bit_length()+7)//8

out = csv.writer(sys.stdout,lineterminator='\n')
out.writerow(('profile','e','tag_space','challenge','e_offset_states','pk_max','sig_max','total_max','complete_aux_tag_blocks_fitting_one_byte_less'))
for profile, c, f, safe_e in [('P130_C11',11,126,67),('P194_C19',19,189,99)]:
    p = c*(1<<f)-1
    for e in [safe_e,safe_e-1]:
        for tags,mode,ch,off in [(128,'dual',9*8**42,2),(1,'dual',9*8**42,2),(1,'forward',2**128,1)]:
            pkw=width(p**6*tags)
            one=p**6*252*2**(9*(e-1))*ch*off
            sigw=width(one*tags)
            complete=(1<<(8*(sigw-1)))//one
            out.writerow((profile,e,tags,mode,off,pkw,sigw,pkw+sigw,complete))
