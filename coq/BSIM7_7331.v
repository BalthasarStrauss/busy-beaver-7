(* BSIM7_7331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44014503918906 ops=20509710 p=10 *)
Lemma bsim_7331_00 : halts (TM_from_str "1RB0LA_1RC0LC_1LB0RD_1LE1RF_0LA---_1RG0RB_0RE1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20509726). vm_cast_no_check (eq_refl (Some true)). Qed.
