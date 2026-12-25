(* BSIM7_992.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134329750867426 ops=34697351 p=12 *)
Lemma bsim_992_00 : halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LB1LE_1RF1RC_0LB0RG_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34697367). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39474757782597 ops=34714981 p=12 *)
Lemma bsim_992_01 : halts (TM_from_str "1RB0RE_0RC0LF_1RD1LC_0RE1RB_1RF0RG_1LB0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34714997). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1688074712112 ops=34785542 p=8 *)
Lemma bsim_992_02 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1LG1LB_0RA1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34785558). vm_cast_no_check (eq_refl (Some true)). Qed.
