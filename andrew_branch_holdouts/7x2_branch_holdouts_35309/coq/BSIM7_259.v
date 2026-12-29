(* BSIM7_259.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14694810776 ops=521182 p=12 *)
Lemma bsim_259_00 : halts (TM_from_str "1RB0RF_1LC0LD_0LD1LC_0RE0LC_1RA1RG_0LG0RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 521198). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18077238845 ops=523769 p=6 *)
Lemma bsim_259_01 : halts (TM_from_str "1RB0LF_1LC0RG_0LE0LD_0RE0LB_1LF---_1LA1RB_0RA1RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 523785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20427500533 ops=535571 p=8 *)
Lemma bsim_259_02 : halts (TM_from_str "1RB---_1LC1RA_0LD0RC_1RE0LF_0RB0RF_0RG1LD_0LB0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535587). vm_cast_no_check (eq_refl (Some true)). Qed.
