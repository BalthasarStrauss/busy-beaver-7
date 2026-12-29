(* BSIM7_144.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15484472593 ops=477854 p=12 *)
Lemma bsim_144_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1LE1LB_0RB0RA_1LG0LD_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15484269405 ops=477854 p=12 *)
Lemma bsim_144_01 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1LE1LB_0RB0RA_1LG0LD_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18581072485 ops=477854 p=12 *)
Lemma bsim_144_02 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1LE1LB_0RB0RA_1RG0LD_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.
