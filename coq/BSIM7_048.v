(* BSIM7_048.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 48) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=939728150089 ops=48079471 p=12 *)
Lemma bsim_048_00 : halts (TM_from_str "1RB0LA_1LC0RE_1RF0LD_1RA0RG_0RC---_0LG0LA_1LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48079487). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=854296542437 ops=48079471 p=12 *)
Lemma bsim_048_01 : halts (TM_from_str "1RB0LA_1LC0RE_1RF0LD_1RA1RG_0RC---_0LG0LA_0LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48079487). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=683497141418 ops=48110405 p=12 *)
Lemma bsim_048_02 : halts (TM_from_str "1RB0RA_0RC1LD_0LD0RA_1RE1LB_0LF---_0LC1LG_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
