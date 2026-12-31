(* BSIM7_15591.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15591) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85158238023646 ops=26304304 p=12 *)
Lemma bsim_15591_00 : halts (TM_from_str "1RB1LA_1RC0LB_0RD0LA_1RE1RB_0RF1RG_1LF1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26304320). vm_cast_no_check (eq_refl (Some true)). Qed.
