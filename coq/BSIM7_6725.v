(* BSIM7_6725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44021046862908 ops=28904293 p=10 *)
Lemma bsim_6725_00 : halts (TM_from_str "1RB0RE_1LC1LB_1RD0LB_---1RA_1LC1RF_0RD1RG_1RD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28904309). vm_cast_no_check (eq_refl (Some true)). Qed.
