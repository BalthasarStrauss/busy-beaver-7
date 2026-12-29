(* BSIM7_401.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27025698403 ops=725389 p=12 *)
Lemma bsim_401_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025698403 ops=725389 p=12 *)
Lemma bsim_401_01 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025698405 ops=725389 p=12 *)
Lemma bsim_401_02 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1RE0LA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725405). vm_cast_no_check (eq_refl (Some true)). Qed.
