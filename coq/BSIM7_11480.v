(* BSIM7_11480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72593087110902 ops=47493147 p=8 *)
Lemma bsim_11480_00 : halts (TM_from_str "1RB0RF_1RC0LB_1LD1RG_0RF1LE_1RA0LB_---1RA_1LD0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47493163). vm_cast_no_check (eq_refl (Some true)). Qed.
