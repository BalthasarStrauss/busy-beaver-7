(* BSIM7_12143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106673989611 ops=28160179 p=12 *)
Lemma bsim_12143_00 : halts (TM_from_str "1RB1RE_1RC0RA_1LD1RB_---1LE_0LD0LF_0LG1LG_1RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28160195). vm_cast_no_check (eq_refl (Some true)). Qed.
