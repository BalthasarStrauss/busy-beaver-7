(* BSIM7_2414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50741547471604 ops=33361301 p=12 *)
Lemma bsim_2414_00 : halts (TM_from_str "1RB0RA_0RC1RA_1RD1RC_1LE---_1RA0LF_1LG0LC_0LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33361317). vm_cast_no_check (eq_refl (Some true)). Qed.
