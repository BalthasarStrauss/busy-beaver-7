(* BSIM7_1814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90475304311 ops=5992462 p=8 *)
Lemma bsim_1814_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_0LE0LC_0LA0LF_1LD---_1RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 5992478). vm_cast_no_check (eq_refl (Some true)). Qed.
