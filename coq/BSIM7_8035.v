(* BSIM7_8035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63582739257735 ops=27457834 p=12 *)
Lemma bsim_8035_00 : halts (TM_from_str "1RB0LA_1RC1RD_1RD0RG_0RE0RA_1LF1RC_1LA---_0RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27457850). vm_cast_no_check (eq_refl (Some true)). Qed.
