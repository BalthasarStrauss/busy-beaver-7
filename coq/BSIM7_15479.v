(* BSIM7_15479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20731852292558 ops=22428830 p=12 *)
Lemma bsim_15479_00 : halts (TM_from_str "1RB0RE_1LC1LB_0RD0LB_1RA1RD_1RD1RF_1RG1RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22428846). vm_cast_no_check (eq_refl (Some true)). Qed.
