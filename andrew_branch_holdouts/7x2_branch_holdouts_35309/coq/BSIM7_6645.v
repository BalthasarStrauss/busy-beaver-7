(* BSIM7_6645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=791675559773 ops=170112405 p=8 *)
Lemma bsim_6645_00 : halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_0LE---_1LA0LF_1LE0LD_0RF0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 170112421). vm_cast_no_check (eq_refl (Some true)). Qed.
