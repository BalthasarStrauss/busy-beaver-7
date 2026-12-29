(* BSIM7_936.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=247684614326 ops=1628907 p=12 *)
Lemma bsim_936_00 : halts (TM_from_str "1RB---_0LC0LG_0RE1RD_1RC0RA_1RF1RG_1RG0RD_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1628923). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=247684614320 ops=1628907 p=12 *)
Lemma bsim_936_01 : halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1RE1RF_1RF0RB_1LG0LF_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1628923). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92347210986 ops=1632990 p=12 *)
Lemma bsim_936_02 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RB_1LE1LF_0LA0RA_0LD0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633006). vm_cast_no_check (eq_refl (Some true)). Qed.
