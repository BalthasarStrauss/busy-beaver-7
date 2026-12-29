(* BSIM7_2470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15716276963814 ops=17038588 p=12 *)
Lemma bsim_2470_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1RD_1LA0RF_0LD0LG_1LC1RA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17038604). vm_cast_no_check (eq_refl (Some true)). Qed.
