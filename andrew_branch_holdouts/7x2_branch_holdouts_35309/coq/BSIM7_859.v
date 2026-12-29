(* BSIM7_859.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900433733 ops=1547596 p=12 *)
Lemma bsim_859_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---1LG_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153901074345 ops=1547596 p=12 *)
Lemma bsim_859_01 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---1RC_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153901394709 ops=1547596 p=12 *)
Lemma bsim_859_02 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1RE0LE_---1LF_1RG0RA_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
