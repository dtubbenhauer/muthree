"""Run the finite checks in the paper, including regenerating the exact table."""
import argparse
import json
import os
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TESTS = [
    ("check_arithmetic.py",),
    ("james_partitions.py",),
    ("check_local_flower.py",),
    ("check_colored_chain.py","--check-to","8"),
    ("check_flower_end.py",),
    ("binary_pairing.py","--through","100"),
    ("check_prism_product.py",),
    ("double_transfer.py",),
    ("binary_seam_audit.py","6"),
    ("binary_matrix_audit.py",),
    ("check_first_flags.py",),
    ("chain_flag_labels.py","--through","3"),
    ("binary_flags.py","2","3","4","5","6","13","16","31"),
    ("layered_flags.py",),
    ("flag_masks.py","--prime","2","--trials","1"),
    ("flag_masks.py","--prime","3","--trials","1"),
    ("check_braden_open_interval.py",),
    ("pruned_flag_masks.py","--scalar","4"),
    ("check_strip_faces.py",),
    ("check_strip.py",),
    ("square_mass.py",),
    ("tensor_mass.py","","T","TT"),
    ("check_annular_faces.py","--max-m","30"),
    ("check_charge.py","--max-m","7"),
    ("check_bounded_charge.py",),
]


def execute(command, env=None):
    print(' '.join(str(v) for v in command),flush=True)
    run(command,cwd=HERE,env=env,check=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sage',action='store_true',help='also run independent full Kostka checks in SageMath')
    args=parser.parse_args()
    python=[sys.executable,'-B']
    for check in TESTS:
        execute([*python,*check])
    with TemporaryDirectory() as folder:
        new=Path(folder)/'regenerated.json'
        execute([*python,'binary_double_transfer.py','--verify-fragments','--table',str(new)])
        supplied=HERE/'binary-double-tables.json'
        if json.loads(new.read_text())!=json.loads(supplied.read_text()):
            raise ValueError('Regenerated Laurent table differs from the supplied data.')
    with TemporaryDirectory() as folder:
        new=Path(folder)/'single.json'
        execute([*python,'color_transfer.py','--table',str(new)])
        if json.loads(new.read_text())!=json.loads((HERE/'single-cell-tables.json').read_text()):
            raise ValueError('Regenerated coloring table differs from the supplied data.')
    with TemporaryDirectory() as folder:
        folder=Path(folder)
        red=folder/'binary13-red.tex'
        web=folder/'binary13-web.tex'
        strata=folder/'layered-strata.tex'
        execute([*python,'binary_pairing.py','--through','4','--example','13',
                 '--draw-red',str(red),'--draw-web',str(web)])
        execute([*python,'layered_flags.py','--k','5','--values','2','3','--figure',str(strata)])
        for generated in (red,web,strata):
            if generated.read_bytes() != (HERE.parent/'figures'/generated.name).read_bytes():
                raise ValueError(f'The generated figure differs from {generated.name}.')
    if args.sage:
        with TemporaryDirectory() as folder:
            sage_env = dict(os.environ, DOT_SAGE=folder)
            execute(['sage','-python','casimir_check.py','2','3','4'], sage_env)
            execute(['sage','-python','charge_sage.py','2','3','4'], sage_env)
            execute(['sage','-python','skew_band_check.py'], sage_env)
    print('All requested checks passed. Both Laurent tables and the three generated drawings agree.')


if __name__=='__main__':
    main()
