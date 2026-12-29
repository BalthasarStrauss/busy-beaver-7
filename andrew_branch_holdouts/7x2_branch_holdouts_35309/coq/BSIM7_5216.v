(* BSIM7_5216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148140658842 ops=87855047 p=10 *)
Lemma bsim_5216_00 : halts (TM_from_str "1RB0LF_1RC1RF_1RD---_1LE1RD_0LA0LB_1RG1LF_0RG0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855063). vm_cast_no_check (eq_refl (Some true)). Qed.
