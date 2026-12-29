(* BSIM7_5101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=204151422833 ops=72436664 p=6 *)
Lemma bsim_5101_00 : halts (TM_from_str "1RB---_1LC1RF_0RD0LC_0LB1RE_0RF1RA_1RB0RG_1RF1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 72436680). vm_cast_no_check (eq_refl (Some true)). Qed.
