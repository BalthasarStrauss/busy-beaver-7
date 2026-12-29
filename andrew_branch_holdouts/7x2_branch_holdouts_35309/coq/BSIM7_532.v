(* BSIM7_532.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77669775150 ops=1070867 p=12 *)
Lemma bsim_532_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_1RE0LD_0RF1LE_1RG0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1070883). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77669775150 ops=1070867 p=12 *)
Lemma bsim_532_01 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_1RE0LD_0RF1LE_1RG0LC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1070883). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=93203343348 ops=1070867 p=12 *)
Lemma bsim_532_02 : halts (TM_from_str "1RB1LD_1RC0RB_1LA1LG_1RE0LD_0RF1LE_0RG0LC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1070883). vm_cast_no_check (eq_refl (Some true)). Qed.
