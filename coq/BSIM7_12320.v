(* BSIM7_12320.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12320) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67547773505621 ops=27645542 p=12 *)
Lemma bsim_12320_00 : halts (TM_from_str "1RB0LD_1LC1RF_1RE0LD_1LC0LD_1RA0RC_0RC1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27645558). vm_cast_no_check (eq_refl (Some true)). Qed.
