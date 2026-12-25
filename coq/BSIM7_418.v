(* BSIM7_418.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 418) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=549543256011 ops=38284800 p=12 *)
Lemma bsim_418_00 : halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LE0LD_1RE1LF_1RE0RC_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38284816). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152855757275421 ops=39931020 p=12 *)
Lemma bsim_418_01 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA0LE_1LF0LG_1RC1LB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39931036). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163431361130 ops=41411843 p=12 *)
Lemma bsim_418_02 : halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_1RE0LC_0RF1RE_1RA1LD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41411859). vm_cast_no_check (eq_refl (Some true)). Qed.
