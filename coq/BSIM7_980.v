(* BSIM7_980.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160221919684 ops=30514006 p=5 *)
Lemma bsim_980_00 : halts (TM_from_str "1RB0RF_0LB1RC_1RD0LG_0RE0RB_1LF1RA_0LC---_0RG0LD") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 30514022). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=160139458258437 ops=30823567 p=12 *)
Lemma bsim_980_01 : halts (TM_from_str "1RB0LE_1RC1LF_1RD1RE_1LE0RA_0LG0LD_---0LA_0LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30823583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=85272520937822 ops=30842966 p=12 *)
Lemma bsim_980_02 : halts (TM_from_str "1RB0RB_1LC1RD_1LD0LC_0RE0LC_1RF0LE_0LF1RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30842982). vm_cast_no_check (eq_refl (Some true)). Qed.
