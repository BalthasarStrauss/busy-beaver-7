(* BSIM7_6887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68255649718 ops=32023323 p=12 *)
Lemma bsim_6887_00 : halts (TM_from_str "1RB1RE_1RC1LG_1LD1LA_1LE1LD_0RF0RB_---1RA_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32023339). vm_cast_no_check (eq_refl (Some true)). Qed.
