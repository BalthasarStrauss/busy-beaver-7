(* BSIM7_148.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17114648384 ops=537283 p=8 *)
Lemma bsim_148_00 : halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 537299). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17114463000 ops=537283 p=8 *)
Lemma bsim_148_01 : halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 537299). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17114463000 ops=537283 p=8 *)
Lemma bsim_148_02 : halts (TM_from_str "1RB0RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 537299). vm_cast_no_check (eq_refl (Some true)). Qed.
