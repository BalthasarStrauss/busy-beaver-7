(* BSIM7_14389.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46784584196 ops=25050268 p=12 *)
Lemma bsim_14389_00 : halts (TM_from_str "1RB1LF_1LC1RG_0RB0RD_---1LE_1LF1RC_1LA0LE_0RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25050284). vm_cast_no_check (eq_refl (Some true)). Qed.
