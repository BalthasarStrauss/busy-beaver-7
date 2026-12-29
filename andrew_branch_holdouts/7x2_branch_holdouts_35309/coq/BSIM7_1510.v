(* BSIM7_1510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=413450974410 ops=2765393 p=12 *)
Lemma bsim_1510_00 : halts (TM_from_str "1RB0LB_1RC---_0RD0RC_1LE1RC_1RF0LA_0LG1LF_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2765409). vm_cast_no_check (eq_refl (Some true)). Qed.
