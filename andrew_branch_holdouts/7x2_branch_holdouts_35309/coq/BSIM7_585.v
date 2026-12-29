(* BSIM7_585.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91082966546 ops=1229245 p=6 *)
Lemma bsim_585_00 : halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1RE0RD_1RF0RB_1LG0LF_1RD0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1229261). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=146173224272 ops=1251336 p=12 *)
Lemma bsim_585_01 : halts (TM_from_str "1RB---_0LC0LG_0RE1RD_1RC1RA_1RF1RG_1RG0RD_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1251352). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=146173224268 ops=1251336 p=12 *)
Lemma bsim_585_02 : halts (TM_from_str "1RB---_1RC1RA_0RD1RB_1RE1RF_1RF0RB_1LG0LF_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1251352). vm_cast_no_check (eq_refl (Some true)). Qed.
