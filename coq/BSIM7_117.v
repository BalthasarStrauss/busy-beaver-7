(* BSIM7_117.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35704151225884 ops=20139668 p=12 *)
Lemma bsim_117_00 : halts (TM_from_str "1RB0RF_0RC1RG_1RD0LG_1LE1RA_0RD0LF_1LE0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20139684). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70205462126422 ops=20383127 p=7 *)
Lemma bsim_117_01 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_0LA0LC_0RF0RG_0RB---_0RD0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20383143). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33891176261573 ops=25216847 p=12 *)
Lemma bsim_117_02 : halts (TM_from_str "1RB---_1LB0RC_0RF1RD_0LE1LF_1LE1LF_0LG1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
