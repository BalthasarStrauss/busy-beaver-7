(* BSIM7_334.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233320544571956 ops=26779990 p=12 *)
Lemma bsim_334_00 : halts (TM_from_str "1RB0LA_1LC0RE_1RG0LD_1LA0RD_0RF1LD_0LF1RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26780006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144391350212 ops=51779386 p=12 *)
Lemma bsim_334_01 : halts (TM_from_str "1RB1RE_1LC1LD_0RA0LD_0LB1RF_1RA1RG_---0RG_0LC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51779402). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=196771566679 ops=67524897 p=12 *)
Lemma bsim_334_02 : halts (TM_from_str "1RB1RA_1RC0LF_1LD0RG_1LE1LD_1RB---_0LA1LF_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67524913). vm_cast_no_check (eq_refl (Some true)). Qed.
