(* BSIM7_17249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48829984741068 ops=23365829 p=12 *)
Lemma bsim_17249_00 : halts (TM_from_str "1RB---_1RC1RF_1LD0RE_1LB0LD_0RF0RA_0LG1RB_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23365845). vm_cast_no_check (eq_refl (Some true)). Qed.
