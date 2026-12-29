(* BSIM7_2005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11894549184 ops=8151351 p=12 *)
Lemma bsim_2005_00 : halts (TM_from_str "1RB1LF_0RC1LG_1LD0RG_1RD0RE_1LC0LF_0RA---_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8151367). vm_cast_no_check (eq_refl (Some true)). Qed.
