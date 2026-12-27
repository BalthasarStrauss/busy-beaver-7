(* BSIM7_6707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30217241703607 ops=26504540 p=12 *)
Lemma bsim_6707_00 : halts (TM_from_str "1RB0RF_0RC0LE_1RD1RC_0LB0RA_1LB1LE_1RE0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26504556). vm_cast_no_check (eq_refl (Some true)). Qed.
