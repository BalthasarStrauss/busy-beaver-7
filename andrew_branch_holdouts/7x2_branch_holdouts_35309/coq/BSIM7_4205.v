(* BSIM7_4205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724201133 ops=48019322 p=12 *)
Lemma bsim_4205_00 : halts (TM_from_str "1RB1RG_0LC---_1RD1LC_1LA1RE_1RF1LG_1RA1RE_0RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019338). vm_cast_no_check (eq_refl (Some true)). Qed.
