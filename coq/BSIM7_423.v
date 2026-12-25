(* BSIM7_423.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37607023729154 ops=71761867 p=8 *)
Lemma bsim_423_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_1RE1LF_0LA0RB_0LG---_1RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 71761883). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8044588281926 ops=72842700 p=12 *)
Lemma bsim_423_01 : halts (TM_from_str "1RB0LE_0LC1RG_1LA1LD_1RA---_0LF0RF_1LB0RG_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72842716). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=434224606208945 ops=85971051 p=12 *)
Lemma bsim_423_02 : halts (TM_from_str "1RB0LG_1RC0LF_1RD0RC_1LE0RC_1LB0LD_0LA0LF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 85971067). vm_cast_no_check (eq_refl (Some true)). Qed.
