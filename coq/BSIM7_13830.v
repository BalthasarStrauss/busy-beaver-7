(* BSIM7_13830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16207365869650 ops=22382604 p=9 *)
Lemma bsim_13830_00 : halts (TM_from_str "1RB0LE_0RC0RB_1LD1RG_0LE---_1LF1LC_1LA0LF_0RF0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22382620). vm_cast_no_check (eq_refl (Some true)). Qed.
