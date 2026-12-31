(* BSIM7_15873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42246159127112 ops=23051627 p=12 *)
Lemma bsim_15873_00 : halts (TM_from_str "1RB0RE_1LC0RB_1RA0LD_0LB0LD_0RF1RC_1RA1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23051643). vm_cast_no_check (eq_refl (Some true)). Qed.
