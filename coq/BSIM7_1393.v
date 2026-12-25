(* BSIM7_1393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95733109860233 ops=23240627 p=12 *)
Lemma bsim_1393_00 : halts (TM_from_str "1RB0RC_0RC0RF_0LD0LG_1RE0LF_1LD0RA_1LD1RC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23240643). vm_cast_no_check (eq_refl (Some true)). Qed.
