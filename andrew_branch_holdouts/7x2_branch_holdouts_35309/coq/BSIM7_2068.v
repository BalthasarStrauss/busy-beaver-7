(* BSIM7_2068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10147509242 ops=8348819 p=8 *)
Lemma bsim_2068_00 : halts (TM_from_str "1RB0LG_1RC0RA_0LD1RF_1LG0LE_1LF1LE_0RB1LD_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 8348835). vm_cast_no_check (eq_refl (Some true)). Qed.
