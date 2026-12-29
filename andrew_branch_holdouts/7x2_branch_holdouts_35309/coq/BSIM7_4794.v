(* BSIM7_4794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10137637611 ops=63821824 p=6 *)
Lemma bsim_4794_00 : halts (TM_from_str "1RB1RA_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 63821840). vm_cast_no_check (eq_refl (Some true)). Qed.
