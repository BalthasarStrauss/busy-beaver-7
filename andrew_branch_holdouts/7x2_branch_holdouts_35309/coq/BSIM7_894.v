(* BSIM7_894.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904597804 ops=1547612 p=12 *)
Lemma bsim_894_00 : halts (TM_from_str "1RB0RG_1LC1RB_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=215467269660 ops=1547612 p=12 *)
Lemma bsim_894_01 : halts (TM_from_str "1RB1RG_1LC0LE_0LG0RD_1RA1RE_1LF1RC_0LD0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184686254034 ops=1547612 p=12 *)
Lemma bsim_894_02 : halts (TM_from_str "1RB1RG_1LC0LE_0LG0RD_1RA1RE_1LF1RC_0LD0LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.
