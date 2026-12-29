(* BSIM7_3697.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37401698932 ops=32425179 p=12 *)
Lemma bsim_3697_00 : halts (TM_from_str "1RB0LB_0RC1LB_1LD1LE_0LE---_1RF1LA_1RD0RG_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425195). vm_cast_no_check (eq_refl (Some true)). Qed.
