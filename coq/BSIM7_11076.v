(* BSIM7_11076.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11076) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17599436932746 ops=29301677 p=10 *)
Lemma bsim_11076_00 : halts (TM_from_str "1RB---_1LC0RA_1RD1RC_1LE0RC_1LF0LF_0LB1LG_0LE0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29301693). vm_cast_no_check (eq_refl (Some true)). Qed.
