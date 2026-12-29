(* BSIM7_681.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904117371 ops=1507563 p=12 *)
Lemma bsim_681_00 : halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117342 ops=1507563 p=12 *)
Lemma bsim_681_01 : halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117348 ops=1507563 p=12 *)
Lemma bsim_681_02 : halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
