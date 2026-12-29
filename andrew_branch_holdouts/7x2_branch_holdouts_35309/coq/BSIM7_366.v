(* BSIM7_366.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38135028167 ops=693282 p=12 *)
Lemma bsim_366_00 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC0RF_1RD1LA_1RE1RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38135028165 ops=693282 p=12 *)
Lemma bsim_366_01 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LC0RF_1RD1LA_1RE1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38134518729 ops=693282 p=12 *)
Lemma bsim_366_02 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD1LA_1LB1RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
