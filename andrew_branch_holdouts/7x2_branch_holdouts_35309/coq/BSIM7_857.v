(* BSIM7_857.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=215459902505 ops=1547596 p=12 *)
Lemma bsim_857_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---0LB_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153901074345 ops=1547596 p=12 *)
Lemma bsim_857_01 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---0LB_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=307798144745 ops=1547596 p=12 *)
Lemma bsim_857_02 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE1LF_1RG0RF_---0LB_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
