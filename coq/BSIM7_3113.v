(* BSIM7_3113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103159766981000 ops=37350356 p=12 *)
Lemma bsim_3113_00 : halts (TM_from_str "1RB0LF_0LB1RC_1RD---_0RE0LA_1RF1RB_1RG1LA_1LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37350372). vm_cast_no_check (eq_refl (Some true)). Qed.
