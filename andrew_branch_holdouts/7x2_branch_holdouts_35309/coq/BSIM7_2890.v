(* BSIM7_2890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36097868650 ops=26147761 p=12 *)
Lemma bsim_2890_00 : halts (TM_from_str "1RB1RA_1LB1RC_1LG0RD_1LE1RC_0LF---_1RD0LC_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
