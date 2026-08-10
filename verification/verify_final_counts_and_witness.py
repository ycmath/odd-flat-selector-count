#!/usr/bin/env python3
"""Final exact-arithmetic replay for FPGSEL C(3,k>=3) v1.0."""
from __future__ import annotations
from math import comb

P2 = {('e','e'),('e','+'),('e','-'),('+','e'),('-','e')}

# Step 1: signed binary-minor envelope.
per_coord_step1 = 11 * 5
M_2min = per_coord_step1 ** 3

# Step 2: e-slice A-sparsity envelope.
M_e_slice = 5**3 * (9**3 + 6*9**2)

# Step 3 / final: BX-forced envelope.
all_A_e = 45**3
one_A_non_e = 3 * 2 * 45**2
M_BX = all_A_e + one_A_non_e
removed_by_BX = M_e_slice - M_BX

# M3-SUFF' witness: Step-2-compatible but not realizable after BX forcing.
witness = {
    'A1': '+', 'A2': 'e', 'A3': 'e',
    'B1S': 'e', 'B1A': 'e', 'B1X': '+l1',
    'B2S': 'e', 'B2A': 'e', 'B2X': 'e',
    'B3S': 'e', 'B3A': 'e', 'B3X': 'e',
}

def signed_minor_ok(w):
    return all((w[f'A{i}'], w[f'B{i}{s}']) in P2 for i in (1,2,3) for s in ('S','A'))

def e_slice_ok(w):
    return sum(w[f'A{i}'] != 'e' for i in (1,2,3)) <= 1

def bx_forced_ok(w):
    return all(not (w[f'A{i}'] != 'e' and w[f'B{i}X'] != 'e') for i in (1,2,3))

# Step 8 interpolation DAG arithmetic.
I = 12
pair_witnesses = comb(I,2)
nu_nodes = sum(comb(I,r) for r in range(3,I+1))
interpolation_nodes = pair_witnesses + nu_nodes

# FP-free factor for n=3,k>=3 from the audited formula.
# S(3,1)=1, S(3,2)=3, S(3,3)=1.
F_3_k_ge_3 = (2*1)**(1*2**2) * (2*2)**(3*2**1) * (2*3)**(1*2**0)
full_factor_product = F_3_k_ge_3 * M_BX

checks = {
    'M_2min_166375': M_2min == 166_375,
    'M_e_slice_151875': M_e_slice == 151_875,
    'M_BX_103275': M_BX == 103_275,
    'removed_by_BX_48600': removed_by_BX == 48_600,
    'witness_signed_minor_ok': signed_minor_ok(witness),
    'witness_e_slice_ok': e_slice_ok(witness),
    'witness_bx_forcing_fails': not bx_forced_ok(witness),
    'pair_witnesses_66': pair_witnesses == 66,
    'nu_nodes_4017': nu_nodes == 4017,
    'interpolation_nodes_4083': interpolation_nodes == 4083,
    'F_3_k_ge_3_393216': F_3_k_ge_3 == 393_216,
    'full_factor_product_40609382400': full_factor_product == 40_609_382_400,
}

print('FPGSEL_C3K_FINAL_V1_EXACT_ARITHMETIC')
print('M_2min_signed_minor', M_2min)
print('M_2min_plus_e_slice', M_e_slice)
print('M_BX_forced_exact_C_3_k_ge_3', M_BX)
print('removed_by_BX_forcing', removed_by_BX)
print('all_A_e_case', all_A_e)
print('one_A_non_e_case', one_A_non_e)
print('pair_witnesses', pair_witnesses)
print('near_unanimity_internal_nodes', nu_nodes)
print('interpolation_nodes', interpolation_nodes)
print('F_3_k_ge_3', F_3_k_ge_3)
print('F_times_C_for_n3_kge3', full_factor_product)
for k,v in checks.items():
    print(k, 'PASS' if v else 'FAIL')
print('status', 'PASS' if all(checks.values()) else 'FAIL')
raise SystemExit(0 if all(checks.values()) else 1)
