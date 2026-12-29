(* BSIM7_189.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51528143632 ops=806934 p=12 *)
Lemma bsim_189_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143633 ops=806934 p=12 *)
Lemma bsim_189_01 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143632 ops=806934 p=12 *)
Lemma bsim_189_02 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE1RG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.
