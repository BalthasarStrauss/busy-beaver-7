(* BSIM7_10910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64832713743 ops=45973486 p=7 *)
Lemma bsim_10910_00 : halts (TM_from_str "1RB1LC_0LC0LF_1RD1LB_1RE1RG_1LA0RA_0LB0RD_---1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 45973502). vm_cast_no_check (eq_refl (Some true)). Qed.
