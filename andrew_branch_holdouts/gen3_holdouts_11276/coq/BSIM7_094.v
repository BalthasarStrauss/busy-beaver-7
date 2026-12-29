(* BSIM7_094.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 94) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10759448411 ops=463459 p=12 *)
Lemma bsim_094_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0RG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759448410 ops=463459 p=12 *)
Lemma bsim_094_01 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0RG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759448411 ops=463459 p=12 *)
Lemma bsim_094_02 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0RG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.
