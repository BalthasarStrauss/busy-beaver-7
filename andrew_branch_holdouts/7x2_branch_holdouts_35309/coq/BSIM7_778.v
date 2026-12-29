(* BSIM7_778.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184685613383 ops=1526277 p=12 *)
Lemma bsim_778_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RF_1RD1LA_1RE1RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184685613385 ops=1526277 p=12 *)
Lemma bsim_778_01 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LC0RF_1RD1LA_1RE1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718803 ops=1526277 p=12 *)
Lemma bsim_778_02 : halts (TM_from_str "1RB0LA_1RC1RE_0LD0LF_1RF1LE_---0LA_1LA0RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
