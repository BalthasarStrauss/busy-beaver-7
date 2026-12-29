(* BSIM7_187.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528143632 ops=806934 p=12 *)
Lemma bsim_187_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1LG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143636 ops=806934 p=12 *)
Lemma bsim_187_01 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1LG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143646 ops=806934 p=12 *)
Lemma bsim_187_02 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.
