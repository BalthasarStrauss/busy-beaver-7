(* BSIM7_3874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923257874372 ops=33065193 p=12 *)
Lemma bsim_3874_00 : halts (TM_from_str "1RB1RA_1RC1RE_1LD1RB_1LE1LD_0LA0LF_0LG0RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
