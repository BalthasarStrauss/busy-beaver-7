(* BSIM7_10750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101660761605140 ops=45062406 p=7 *)
Lemma bsim_10750_00 : halts (TM_from_str "1RB0LG_0RC1RG_1LD0RB_0LE0LD_1RA0RF_0LC---_1RE0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 45062422). vm_cast_no_check (eq_refl (Some true)). Qed.
