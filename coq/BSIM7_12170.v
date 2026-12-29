(* BSIM7_12170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=452025926556 ops=31831231 p=9 *)
Lemma bsim_12170_00 : halts (TM_from_str "1RB1LD_1LC1LD_0RA0RD_1RG1RE_1RF0LE_1LB0RC_---1RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31831247). vm_cast_no_check (eq_refl (Some true)). Qed.
