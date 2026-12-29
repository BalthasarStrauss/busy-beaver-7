(* BSIM7_237.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387466318 ops=498574 p=12 *)
Lemma bsim_237_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_1RC0RF_---0LC_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387466318 ops=498574 p=12 *)
Lemma bsim_237_01 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_1RC0RF_---0LC_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580330568 ops=500363 p=12 *)
Lemma bsim_237_02 : halts (TM_from_str "1RB---_1RC0LA_0RD0RC_1LE1LB_0LF0LB_1LG0RD_0RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.
