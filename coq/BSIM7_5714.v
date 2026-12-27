(* BSIM7_5714.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5714) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13174328645695 ops=20041433 p=12 *)
Lemma bsim_5714_00 : halts (TM_from_str "1RB1RF_0RC---_1RD1RA_1LE1LG_1RD0LF_1RC0LG_1LF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20041449). vm_cast_no_check (eq_refl (Some true)). Qed.
