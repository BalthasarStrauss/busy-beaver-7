(* BSIM7_13192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103673818792630 ops=30051477 p=12 *)
Lemma bsim_13192_00 : halts (TM_from_str "1RB0RA_0RC0LF_0RD1LG_1LE0RC_0LE1LF_1LB0LC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30051493). vm_cast_no_check (eq_refl (Some true)). Qed.
