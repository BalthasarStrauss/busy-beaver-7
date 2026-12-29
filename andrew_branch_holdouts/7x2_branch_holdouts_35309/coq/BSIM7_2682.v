(* BSIM7_2682.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26710947729 ops=19535231 p=5 *)
Lemma bsim_2682_00 : halts (TM_from_str "1RB---_1LB1RC_0RE1LD_0LC0LD_1RF0RG_0RB1RF_0RD0RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 19535247). vm_cast_no_check (eq_refl (Some true)). Qed.
