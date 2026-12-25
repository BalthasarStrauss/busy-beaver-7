(* BSIM7_562.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73952167948 ops=42951643 p=12 *)
Lemma bsim_562_00 : halts (TM_from_str "1RB1RG_1RC1RA_0RD1LA_1LE1RC_0LF0LD_1LA0LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42951659). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116728388606 ops=43114089 p=12 *)
Lemma bsim_562_01 : halts (TM_from_str "1RB0RF_1LC0RG_1LD1LB_1RD1LE_1LF1RE_---0LC_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43114105). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=95941695416 ops=43649323 p=12 *)
Lemma bsim_562_02 : halts (TM_from_str "1RB1RD_1LC0RF_1RD1LC_1RA0LE_0RC1LD_1RG0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43649339). vm_cast_no_check (eq_refl (Some true)). Qed.
