(* BSIM7_514.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152822039930 ops=967524 p=10 *)
Lemma bsim_514_00 : halts (TM_from_str "1RB---_0LC0LE_1RC1LD_1LE1RF_1LB0LG_1LB0RF_0LA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 967540). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50771309863 ops=971327 p=12 *)
Lemma bsim_514_01 : halts (TM_from_str "1RB---_0RC0LD_1LD1RA_1LE1RF_1LF0LE_1RG0RB_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 971343). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50770589967 ops=971327 p=12 *)
Lemma bsim_514_02 : halts (TM_from_str "1RB---_0RC0LD_1LD1RA_1LE1RF_1LF0LE_1RG0RB_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 971343). vm_cast_no_check (eq_refl (Some true)). Qed.
