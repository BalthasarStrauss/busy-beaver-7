(* BSIM7_7200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83384725740405 ops=35229606 p=12 *)
Lemma bsim_7200_00 : halts (TM_from_str "1RB0LG_1RC0RB_0RD1RE_0LE---_1LF1LB_0RG1LG_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35229622). vm_cast_no_check (eq_refl (Some true)). Qed.
