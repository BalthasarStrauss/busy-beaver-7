(* BSIM7_687.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904117329 ops=1507563 p=12 *)
Lemma bsim_687_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0RF1LG_1RA1LB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117313 ops=1507563 p=12 *)
Lemma bsim_687_01 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0RF1LG_1RA1LB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117311 ops=1507563 p=12 *)
Lemma bsim_687_02 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0RF1LG_1RG1LB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
