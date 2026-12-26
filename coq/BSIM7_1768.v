(* BSIM7_1768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211839347241204 ops=26007745 p=12 *)
Lemma bsim_1768_00 : halts (TM_from_str "1RB0RF_1LC1LB_1LE0LD_1LB0RG_1RA---_1RD1LE_0RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26007761). vm_cast_no_check (eq_refl (Some true)). Qed.
