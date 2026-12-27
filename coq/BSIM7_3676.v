(* BSIM7_3676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35191317627449 ops=23542281 p=12 *)
Lemma bsim_3676_00 : halts (TM_from_str "1RB---_1RC1RG_0RD1RA_1RE0RD_1LF1RB_1RG0LF_0LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23542297). vm_cast_no_check (eq_refl (Some true)). Qed.
