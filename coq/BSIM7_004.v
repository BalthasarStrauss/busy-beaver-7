(* BSIM7_004.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37629202152 ops=21043420 p=12 *)
Lemma bsim_004_00 : halts (TM_from_str "1RB0RF_0RC0LE_1LC0LD_1RA1LF_0RD1LB_0LE0RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21043436). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43245763950 ops=21108296 p=12 *)
Lemma bsim_004_01 : halts (TM_from_str "1RB1RF_1RC1LB_0RD1RE_1LD0LB_0RF0RA_0RG0RD_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21108312). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26639084657 ops=21212258 p=12 *)
Lemma bsim_004_02 : halts (TM_from_str "1RB1LC_0RC0RA_0LD1RG_1LE1LC_0RF1LD_---1RB_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
