(* BSIM7_182.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30545777465 ops=806803 p=12 *)
Lemma bsim_182_00 : halts (TM_from_str "1RB1RG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777462 ops=806803 p=12 *)
Lemma bsim_182_01 : halts (TM_from_str "1RB1RG_1RC0RC_0RD0RB_0LE0RF_1LF1RE_0LA0LE_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806819). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51528143636 ops=806934 p=12 *)
Lemma bsim_182_02 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LA0LC_0LB0LF_0LE0LG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806950). vm_cast_no_check (eq_refl (Some true)). Qed.
