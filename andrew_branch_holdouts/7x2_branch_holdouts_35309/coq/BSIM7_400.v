(* BSIM7_400.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27025698407 ops=725389 p=12 *)
Lemma bsim_400_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025698401 ops=725389 p=12 *)
Lemma bsim_400_01 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025698397 ops=725389 p=12 *)
Lemma bsim_400_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.
