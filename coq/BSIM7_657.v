(* BSIM7_657.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528657188434 ops=29471573 p=12 *)
Lemma bsim_657_00 : halts (TM_from_str "1RB1LD_0LC0LG_1LE0RD_1LB1LE_1RF0LA_0RD0RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52137595053 ops=29476381 p=6 *)
Lemma bsim_657_01 : halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1RG0LE_1LB1LF_1LG---_1LB0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29476397). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61180263066628 ops=29629734 p=12 *)
Lemma bsim_657_02 : halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_1RE1RA_1RA---_0RG0RG_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29629750). vm_cast_no_check (eq_refl (Some true)). Qed.
