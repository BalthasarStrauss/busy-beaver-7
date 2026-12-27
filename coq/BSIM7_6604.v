(* BSIM7_6604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66719887603123 ops=35231354 p=12 *)
Lemma bsim_6604_00 : halts (TM_from_str "1RB1RD_0LC1LD_1LF1RD_0RE1RG_1RC1LE_0RB0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35231370). vm_cast_no_check (eq_refl (Some true)). Qed.
