(* BSIM7_622.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904117314 ops=1507560 p=12 *)
Lemma bsim_622_00 : halts (TM_from_str "1RB0LE_0LC1RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124062575 ops=1507560 p=12 *)
Lemma bsim_622_01 : halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LE1RB_1RF0LE_0LC0LD_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122941501 ops=1507560 p=12 *)
Lemma bsim_622_02 : halts (TM_from_str "1RB0RG_0RC0RA_1RD1LE_1LE1RB_1RF0LE_0LC0RC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
