(* BSIM7_16501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10267964152304 ops=22069518 p=12 *)
Lemma bsim_16501_00 : halts (TM_from_str "1RB0RC_0LC0RA_1LF0RD_1LE1RC_0RD---_1LA1LG_0LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22069534). vm_cast_no_check (eq_refl (Some true)). Qed.
