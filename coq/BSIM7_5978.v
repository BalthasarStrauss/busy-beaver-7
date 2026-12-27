(* BSIM7_5978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110053875544497 ops=29859160 p=12 *)
Lemma bsim_5978_00 : halts (TM_from_str "1RB0LF_1RC1RG_0RD---_1RE1RD_1LE0RA_1LA1LF_1LD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29859176). vm_cast_no_check (eq_refl (Some true)). Qed.
