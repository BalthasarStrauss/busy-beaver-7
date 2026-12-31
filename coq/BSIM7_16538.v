(* BSIM7_16538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14597271813657 ops=22230768 p=12 *)
Lemma bsim_16538_00 : halts (TM_from_str "1RB0RA_1LC0RB_1LD0LB_0LE0RF_1LF0RB_1RA1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22230784). vm_cast_no_check (eq_refl (Some true)). Qed.
