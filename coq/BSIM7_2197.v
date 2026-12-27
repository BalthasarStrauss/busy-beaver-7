(* BSIM7_2197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337108142784 ops=30950384 p=12 *)
Lemma bsim_2197_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD1LA_0RC1LE_0LC0LE_1RA0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30950400). vm_cast_no_check (eq_refl (Some true)). Qed.
