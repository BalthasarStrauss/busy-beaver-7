(* BSIM7_366.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=218664783169993 ops=72786691 p=12 *)
Lemma bsim_366_00 : halts (TM_from_str "1RB1RE_1LC1RA_1RB1LD_0RB0LF_1LF1RD_---1LG_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72786707). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=147623721788433 ops=77838892 p=12 *)
Lemma bsim_366_01 : halts (TM_from_str "1RB0LC_1LB0RC_1RF0LD_1LE---_1RF0LF_1RB0LG_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77838908). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=586274640562040 ops=89407703 p=12 *)
Lemma bsim_366_02 : halts (TM_from_str "1RB1LD_1RC1RA_0LA0RB_1LG1RE_0LA1LF_0LE0LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 89407719). vm_cast_no_check (eq_refl (Some true)). Qed.
