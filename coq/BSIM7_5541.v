(* BSIM7_5541.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36191478231684 ops=22407533 p=12 *)
Lemma bsim_5541_00 : halts (TM_from_str "1RB0RC_0LC0LB_1RE1RD_1LE---_0RG1RF_1RE1LB_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22407549). vm_cast_no_check (eq_refl (Some true)). Qed.
