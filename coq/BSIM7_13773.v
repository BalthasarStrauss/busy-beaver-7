(* BSIM7_13773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19770690040972 ops=21694227 p=10 *)
Lemma bsim_13773_00 : halts (TM_from_str "1RB---_1LC1RG_1RD0LC_1RE0LG_1LG0RF_0LC0RA_0RD0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21694243). vm_cast_no_check (eq_refl (Some true)). Qed.
