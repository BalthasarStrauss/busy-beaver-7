(* BSIM7_269.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17023024091 ops=535573 p=8 *)
Lemma bsim_269_00 : halts (TM_from_str "1RB1LF_1LC1RA_0LD0RC_1RE0LF_0RB0RG_1LC1LD_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931705 ops=535573 p=8 *)
Lemma bsim_269_01 : halts (TM_from_str "1RB1LF_1LC1RA_0LD0RC_1RE0LF_0RB0RG_1LC1LD_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20427592978 ops=535573 p=8 *)
Lemma bsim_269_02 : halts (TM_from_str "1RB1LG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_0RG1LD_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.
