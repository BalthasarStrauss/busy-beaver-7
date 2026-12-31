(* BSIM7_17079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126079306827 ops=22878642 p=9 *)
Lemma bsim_17079_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LD0RA_1LD0RA_1LF1LG_0LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.
