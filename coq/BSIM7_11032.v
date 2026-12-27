(* BSIM7_11032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58863953101 ops=22664431 p=12 *)
Lemma bsim_11032_00 : halts (TM_from_str "1RB0RG_0RC---_0RD1RD_1LE1RD_1LF0LF_0LA1LG_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22664447). vm_cast_no_check (eq_refl (Some true)). Qed.
