(* BSIM7_5773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211839347241204 ops=26007745 p=12 *)
Lemma bsim_5773_00 : halts (TM_from_str "1RB---_1LC0RF_1LA0LD_1LE0RG_1LC1LE_1RD1LA_0RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26007761). vm_cast_no_check (eq_refl (Some true)). Qed.
