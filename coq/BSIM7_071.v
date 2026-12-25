(* BSIM7_071.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 71) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=294610816986 ops=67308087 p=12 *)
Lemma bsim_071_00 : halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0RE0RG_1RA1RF_0RE0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67308103). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=590840630174 ops=67480807 p=12 *)
Lemma bsim_071_01 : halts (TM_from_str "1RB0LF_1RC1LD_0RD0RB_1LE0LA_1LB1RF_1RA0LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67480823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=206158432675 ops=68157541 p=12 *)
Lemma bsim_071_02 : halts (TM_from_str "1RB0RE_1LC1LB_1LD1RC_1RE1LB_0LF1RA_1RE1LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68157557). vm_cast_no_check (eq_refl (Some true)). Qed.
