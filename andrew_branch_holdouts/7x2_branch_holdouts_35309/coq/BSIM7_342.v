(* BSIM7_342.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17679069609 ops=668699 p=12 *)
Lemma bsim_342_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1LE1RC_0LB1LE_1LE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668715). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23571859215 ops=668699 p=12 *)
Lemma bsim_342_01 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0RC_1LE1RC_0LB1LE_1RE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668715). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23571859188 ops=668699 p=12 *)
Lemma bsim_342_02 : halts (TM_from_str "1RB0RF_1RC1LF_0RD0RC_1LE1RC_0LB1LE_1RE0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668715). vm_cast_no_check (eq_refl (Some true)). Qed.
