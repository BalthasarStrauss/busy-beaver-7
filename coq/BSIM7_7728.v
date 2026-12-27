(* BSIM7_7728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397748523007 ops=29158335 p=12 *)
Lemma bsim_7728_00 : halts (TM_from_str "1RB1RD_1RC1RA_1LB0RG_0LE---_0LA0LF_1LE1LF_1RC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158351). vm_cast_no_check (eq_refl (Some true)). Qed.
