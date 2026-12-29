(* BSIM7_4785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128008833810 ops=63456619 p=12 *)
Lemma bsim_4785_00 : halts (TM_from_str "1RB---_1LC1LB_1LD1RC_1RE0LB_0RF1RF_1LG0RE_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63456635). vm_cast_no_check (eq_refl (Some true)). Qed.
