(* BSIM7_3641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=562950087640821 ops=39985195 p=12 *)
Lemma bsim_3641_00 : halts (TM_from_str "1RB0RD_1LC0LB_1RE1RD_1RF1LB_1RA0RF_1RG---_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39985211). vm_cast_no_check (eq_refl (Some true)). Qed.
