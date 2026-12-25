(* BSIM7_321.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51955320426862 ops=22086594 p=12 *)
Lemma bsim_321_00 : halts (TM_from_str "1RB1LF_1RC0LA_1RD0RB_1LE0RC_1RB1LE_1LB1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086610). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54024227623768 ops=22782381 p=9 *)
Lemma bsim_321_01 : halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1LA0LE_1LC1LF_1RC1LG_1LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22782397). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=81760997739 ops=28998134 p=12 *)
Lemma bsim_321_02 : ~ halts (TM_from_str "1RB0LG_1LC0RE_1LB1LD_1RB1LF_0RB1RA_1LC---_1LA1LG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 28998150). vm_cast_no_check (eq_refl (Some false)). Qed.
