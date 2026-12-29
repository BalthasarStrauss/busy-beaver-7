(* BSIM7_2606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22274405960 ops=18082322 p=12 *)
Lemma bsim_2606_00 : halts (TM_from_str "1RB0LE_1RC1RA_1LD---_1LA1LD_0RF1LA_1RG1LF_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18082338). vm_cast_no_check (eq_refl (Some true)). Qed.
