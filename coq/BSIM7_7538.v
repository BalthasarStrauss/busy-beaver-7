(* BSIM7_7538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78699166148024 ops=23974001 p=12 *)
Lemma bsim_7538_00 : halts (TM_from_str "1RB0LE_1RC1LB_1LD0LG_1RE1LA_1LC1RF_1LE0RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23974017). vm_cast_no_check (eq_refl (Some true)). Qed.
