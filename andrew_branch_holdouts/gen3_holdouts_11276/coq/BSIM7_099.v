(* BSIM7_099.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 99) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10759448408 ops=463459 p=12 *)
Lemma bsim_099_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=10759448405 ops=463459 p=12 *)
Lemma bsim_099_01 : ~ halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1RF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=10759448410 ops=463459 p=12 *)
Lemma bsim_099_02 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA1RG_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.
