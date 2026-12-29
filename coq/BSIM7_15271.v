(* BSIM7_15271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42703236167805 ops=26346966 p=6 *)
Lemma bsim_15271_00 : halts (TM_from_str "1RB1RA_0RC0LB_1RD0RC_1LE0RG_---1LF_1LG0LF_1RA1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26346982). vm_cast_no_check (eq_refl (Some true)). Qed.
