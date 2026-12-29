(* BSIM7_11910.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11910) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94299337116 ops=34477261 p=12 *)
Lemma bsim_11910_00 : halts (TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RB1LC_0RA0RF_1RE0RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34477277). vm_cast_no_check (eq_refl (Some true)). Qed.
