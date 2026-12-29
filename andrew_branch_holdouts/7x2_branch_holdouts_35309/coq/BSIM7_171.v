(* BSIM7_171.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18676334329 ops=479070 p=12 *)
Lemma bsim_171_00 : halts (TM_from_str "1RB1RF_1LC0RB_0RD0LD_1LE1RB_1RB1LF_1RC0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18677251057 ops=479080 p=12 *)
Lemma bsim_171_01 : halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_0LA0RA_1LD0RF_0RG---_1LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479096). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12470684038 ops=479866 p=12 *)
Lemma bsim_171_02 : halts (TM_from_str "1RB---_0RC0LA_0RD1RC_1LE1RF_1LF0LE_1RC0RG_1RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479882). vm_cast_no_check (eq_refl (Some true)). Qed.
