(* BSIM7_7509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913869663688 ops=23298342 p=12 *)
Lemma bsim_7509_00 : halts (TM_from_str "1RB0RA_1LC1LF_1RA1LD_1LE1LG_0LC0RC_---1RG_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298358). vm_cast_no_check (eq_refl (Some true)). Qed.
