(* BSIM7_9170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72929609835 ops=32812495 p=6 *)
Lemma bsim_9170_00 : halts (TM_from_str "1RB1RG_1LC1RA_0RD0LC_0LB1RE_0RF---_0LB0RG_1RF1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32812511). vm_cast_no_check (eq_refl (Some true)). Qed.
