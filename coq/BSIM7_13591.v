(* BSIM7_13591.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13591) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53224742171 ops=21211789 p=12 *)
Lemma bsim_13591_00 : halts (TM_from_str "1RB1RF_0LC1RA_1LG1RD_0LD1LE_0LF0LA_0RA1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
