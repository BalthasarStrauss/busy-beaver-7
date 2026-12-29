(* BSIM7_13389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=174197470336205 ops=30916050 p=12 *)
Lemma bsim_13389_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LB0LE_1LC0LF_1LA0LB_0RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30916066). vm_cast_no_check (eq_refl (Some true)). Qed.
