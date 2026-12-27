(* BSIM7_9802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=279055555783991 ops=42984609 p=12 *)
Lemma bsim_9802_00 : halts (TM_from_str "1RB0LG_1LB1RC_1RA1RD_0RE0RA_1LF1RA_0LA0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42984625). vm_cast_no_check (eq_refl (Some true)). Qed.
