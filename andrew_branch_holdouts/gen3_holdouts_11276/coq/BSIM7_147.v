(* BSIM7_147.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17040260195 ops=535899 p=8 *)
Lemma bsim_147_00 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535915). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17040075271 ops=535899 p=8 *)
Lemma bsim_147_01 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535915). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17041147599 ops=535967 p=8 *)
Lemma bsim_147_02 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535983). vm_cast_no_check (eq_refl (Some true)). Qed.
