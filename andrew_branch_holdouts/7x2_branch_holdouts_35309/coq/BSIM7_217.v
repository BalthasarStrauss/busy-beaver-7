(* BSIM7_217.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12621233263 ops=490646 p=8 *)
Lemma bsim_217_00 : halts (TM_from_str "1RB1RA_1LC0RC_1LF0RD_0LF1LE_1LD0LE_0RG1LD_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490662). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11719993665 ops=490646 p=8 *)
Lemma bsim_217_01 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_0LE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490662). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11719993665 ops=490646 p=8 *)
Lemma bsim_217_02 : halts (TM_from_str "1RB1RA_1LC0RG_0RC1LD_0RA1LE_1LF0LE_0LC---_1LE0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 490662). vm_cast_no_check (eq_refl (Some true)). Qed.
