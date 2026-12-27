(* BSIM7_6034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199033382635516 ops=37162524 p=12 *)
Lemma bsim_6034_00 : halts (TM_from_str "1RB1RC_1RC0RF_1LD0LG_0RE0LE_0LC1LA_0RA---_1LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37162540). vm_cast_no_check (eq_refl (Some true)). Qed.
