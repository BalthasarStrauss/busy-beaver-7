(* BSIM7_155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153898448649360 ops=86815605 p=4 *)
Lemma bsim_155_00 : halts (TM_from_str "1RB0LE_1RC0RF_0RD0RB_1LE0RA_1LA0LD_1RB1RG_1RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 86815621). vm_cast_no_check (eq_refl (Some true)). Qed.
