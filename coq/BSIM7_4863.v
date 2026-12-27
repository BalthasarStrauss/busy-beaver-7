(* BSIM7_4863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7847945166037 ops=33194914 p=5 *)
Lemma bsim_4863_00 : halts (TM_from_str "1RB0RF_1RC1RG_1LD1RB_1LF0LE_---0LC_0LG0RG_1RA0RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 33194930). vm_cast_no_check (eq_refl (Some true)). Qed.
