(* BSIM7_253.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29504312147 ops=54986826 p=4 *)
Lemma bsim_253_00 : halts (TM_from_str "1RB0LF_1RC0LC_1LD1RG_0RC0LE_0RF0LB_1LA1RD_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 54986842). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=372784967968 ops=65907311 p=12 *)
Lemma bsim_253_01 : halts (TM_from_str "1RB1LF_1LC0RG_0LC1LD_1RE1RF_1RA0RE_1RD0LA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65907327). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=345639915367 ops=67902108 p=12 *)
Lemma bsim_253_02 : halts (TM_from_str "1RB0RE_1LC0LA_1RA1LD_0LC1RG_1RF0LA_1RG0RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67902124). vm_cast_no_check (eq_refl (Some true)). Qed.
