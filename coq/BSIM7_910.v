(* BSIM7_910.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38663421415 ops=20382758 p=12 *)
Lemma bsim_910_00 : halts (TM_from_str "1RB0RC_0LC1RA_0LD1LC_1LE1LA_1RF1RG_0RA0RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20382774). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35914913947318 ops=20561186 p=12 *)
Lemma bsim_910_01 : halts (TM_from_str "1RB0RB_1RC0RE_0RD0RG_0LE0LD_1LB1RF_1LD---_0RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20561202). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52828570474 ops=20670017 p=12 *)
Lemma bsim_910_02 : halts (TM_from_str "1RB0RB_1RC1LD_0LD1RE_1LB1LC_1RG0RF_1RD1RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20670033). vm_cast_no_check (eq_refl (Some true)). Qed.
