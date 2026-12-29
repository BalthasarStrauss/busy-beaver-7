(* BSIM7_946.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92347211009 ops=1632993 p=12 *)
Lemma bsim_946_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA0RA_1LE1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92345609467 ops=1632993 p=12 *)
Lemma bsim_946_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1LE1LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92345609463 ops=1632993 p=12 *)
Lemma bsim_946_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1LE1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.
