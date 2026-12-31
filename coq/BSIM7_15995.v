(* BSIM7_15995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76907847582 ops=23641873 p=12 *)
Lemma bsim_15995_00 : halts (TM_from_str "1RB0RA_1LC0LD_1RD1LD_0LB0RE_1RA1LF_0LE0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23641889). vm_cast_no_check (eq_refl (Some true)). Qed.
