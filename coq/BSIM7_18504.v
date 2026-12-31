(* BSIM7_18504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20982674476893 ops=22846279 p=12 *)
Lemma bsim_18504_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LD0LB_0LE1LB_1RA0LG_1RA1LA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22846295). vm_cast_no_check (eq_refl (Some true)). Qed.
