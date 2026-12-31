(* BSIM7_18188.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14249090935481 ops=21682128 p=12 *)
Lemma bsim_18188_00 : halts (TM_from_str "1RB1RF_1RC0RF_1LD0RA_0LG1LE_1RA0LB_0LC1RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21682144). vm_cast_no_check (eq_refl (Some true)). Qed.
