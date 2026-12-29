(* BSIM7_393.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48238886606 ops=718825 p=12 *)
Lemma bsim_393_00 : halts (TM_from_str "1RB---_0LC0LG_0RE1RD_1RC1LA_1RF1RG_1RG0RD_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 718841). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48238886604 ops=718825 p=12 *)
Lemma bsim_393_01 : halts (TM_from_str "1RB---_1RC0LA_0RD1RB_1RE1RF_1RF0RB_1LG0LF_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 718841). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48238886604 ops=718825 p=12 *)
Lemma bsim_393_02 : halts (TM_from_str "1RB---_1RC1LA_0RD1RB_1RE1RF_1RF0RB_1LG0LF_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 718841). vm_cast_no_check (eq_refl (Some true)). Qed.
