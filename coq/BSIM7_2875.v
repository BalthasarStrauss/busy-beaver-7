(* BSIM7_2875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106341586967 ops=35913783 p=12 *)
Lemma bsim_2875_00 : halts (TM_from_str "1RB0LC_1LC1LB_0LD1LA_1RE0LB_0RF0RG_1RB0RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35913799). vm_cast_no_check (eq_refl (Some true)). Qed.
