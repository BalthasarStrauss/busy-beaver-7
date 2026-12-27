(* BSIM7_10978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75005349056202 ops=46417583 p=12 *)
Lemma bsim_10978_00 : halts (TM_from_str "1RB0LF_1RC0RA_0RD1RA_1RE0LA_1LF0RG_1LA0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46417599). vm_cast_no_check (eq_refl (Some true)). Qed.
