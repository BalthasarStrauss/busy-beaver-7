(* BSIM7_15021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52843830414 ops=20667419 p=12 *)
Lemma bsim_15021_00 : halts (TM_from_str "1RB1LE_1LC1LF_1RF1RD_0RC1LE_1LG0LB_1LD1RC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20667435). vm_cast_no_check (eq_refl (Some true)). Qed.
