(* BSIM7_11797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67229360607020 ops=24417751 p=10 *)
Lemma bsim_11797_00 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_1LE1LG_0LF0RB_1LB0LC_1RE0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24417767). vm_cast_no_check (eq_refl (Some true)). Qed.
