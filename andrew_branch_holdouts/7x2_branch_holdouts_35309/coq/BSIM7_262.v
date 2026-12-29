(* BSIM7_262.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 262) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20427500591 ops=535573 p=8 *)
Lemma bsim_262_00 : halts (TM_from_str "1RB---_1LC1RA_0LD0RC_1RE0LF_0RB0RF_0RG1LD_0LB1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17023116475 ops=535573 p=8 *)
Lemma bsim_262_01 : halts (TM_from_str "1RB0LE_1LC1RA_0LD0RC_1RE0LF_0RB0LG_1LC1LD_---0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17023024089 ops=535573 p=8 *)
Lemma bsim_262_02 : halts (TM_from_str "1RB0LE_1LC1RA_0LD0RC_1RE0LF_0RB0LG_1LC1LD_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.
