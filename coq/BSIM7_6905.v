(* BSIM7_6905.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6905) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111963454594783 ops=34223259 p=12 *)
Lemma bsim_6905_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RE0RD_0RG0LE_1LF1RC_1LA0LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34223275). vm_cast_no_check (eq_refl (Some true)). Qed.
