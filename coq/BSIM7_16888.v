(* BSIM7_16888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913874418588 ops=23298342 p=12 *)
Lemma bsim_16888_00 : halts (TM_from_str "1RB0RA_1LC0LG_1RA1LD_1LE1LF_1RD0RC_0LB0LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298358). vm_cast_no_check (eq_refl (Some true)). Qed.
