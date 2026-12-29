(* BSIM7_4663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104318380532 ops=54426172 p=6 *)
Lemma bsim_4663_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA0RG_1RA1RD_0RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 54426188). vm_cast_no_check (eq_refl (Some true)). Qed.
