(* BSIM7_4361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6068381787604 ops=33617779 p=12 *)
Lemma bsim_4361_00 : halts (TM_from_str "1RB0RF_0RC1RG_1RD1LE_1RE0RA_1LC0LE_0LC1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33617795). vm_cast_no_check (eq_refl (Some true)). Qed.
