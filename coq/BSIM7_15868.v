(* BSIM7_15868.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15868) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21501436648371 ops=22878642 p=9 *)
Lemma bsim_15868_00 : halts (TM_from_str "1RB0LE_0LC1RA_0RD1RC_1LD0RA_1LF1LG_0LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.
