(* BSIM7_5664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59807908621 ops=35785400 p=6 *)
Lemma bsim_5664_00 : halts (TM_from_str "1RB1LE_1RC1LG_1RD0RC_0LA1LD_0LF1LC_0LB0RC_---0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35785416). vm_cast_no_check (eq_refl (Some true)). Qed.
