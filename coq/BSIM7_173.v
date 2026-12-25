(* BSIM7_173.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=334497188709 ops=67035048 p=12 *)
Lemma bsim_173_00 : halts (TM_from_str "1RB0LF_0RC1RC_1LD1RB_0RB1LE_1LF1LD_1RG1LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67035064). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74046605056 ops=92502943 p=8 *)
Lemma bsim_173_01 : halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0RE1LF_0LF1LE_1LC0RA_1LB1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 92502959). vm_cast_no_check (eq_refl (Some true)). Qed.
