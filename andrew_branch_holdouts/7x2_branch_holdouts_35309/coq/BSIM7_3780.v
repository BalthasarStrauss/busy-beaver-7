(* BSIM7_3780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37386323156 ops=32425225 p=12 *)
Lemma bsim_3780_00 : halts (TM_from_str "1RB0RB_1LC1RB_1RG0LD_1RE1LD_0LF1RA_1RC1LB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425241). vm_cast_no_check (eq_refl (Some true)). Qed.
