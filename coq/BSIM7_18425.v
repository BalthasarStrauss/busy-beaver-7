(* BSIM7_18425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53224742171 ops=21211789 p=12 *)
Lemma bsim_18425_00 : halts (TM_from_str "1RB1RF_0LC1RA_0LD1RC_---1LE_0LF0LA_0RA1LG_1LD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211805). vm_cast_no_check (eq_refl (Some true)). Qed.
