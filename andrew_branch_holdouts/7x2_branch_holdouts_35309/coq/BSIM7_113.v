(* BSIM7_113.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086728 ops=447533 p=12 *)
Lemma bsim_113_00 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RF0RC_1RB0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086730 ops=447533 p=12 *)
Lemma bsim_113_01 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RF0RC_1RB0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086741 ops=447534 p=12 *)
Lemma bsim_113_02 : halts (TM_from_str "1RB---_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RG0RC_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.
