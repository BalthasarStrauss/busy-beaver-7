(* BSIM7_061.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 61) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3921470337092 ops=56711675 p=12 *)
Lemma bsim_061_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RB_1LE1RG_1RB1LD_1LD0RA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56711691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125100105225666 ops=57320812 p=12 *)
Lemma bsim_061_01 : halts (TM_from_str "1RB1RD_1LC1RE_1RD1LB_0RA1LE_0RF0LC_0RA0RG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57320828). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211208902762 ops=57332468 p=12 *)
Lemma bsim_061_02 : halts (TM_from_str "1RB0LE_1LC1LB_0RF0LD_0RE1LC_1RC1RG_---1RG_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57332484). vm_cast_no_check (eq_refl (Some true)). Qed.
