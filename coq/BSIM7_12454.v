(* BSIM7_12454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215807 ops=23042101 p=12 *)
Lemma bsim_12454_00 : halts (TM_from_str "1RB0LG_0LC0RF_1LD1LC_0LE1LA_0RA1LE_1LG0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
