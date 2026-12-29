(* BSIM7_954.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123132710992 ops=1707759 p=12 *)
Lemma bsim_954_00 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_1RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707775). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123131109452 ops=1707759 p=12 *)
Lemma bsim_954_01 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LG_0RB0LF_1RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707775). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123131109450 ops=1707759 p=12 *)
Lemma bsim_954_02 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE1RB_0RF0LE_0LD1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707775). vm_cast_no_check (eq_refl (Some true)). Qed.
