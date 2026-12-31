(* BSIM7_17380.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17380) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275859480475 ops=20306528 p=12 *)
Lemma bsim_17380_00 : halts (TM_from_str "1RB---_1RC1RB_0RD1RE_0LE1RG_1LF0RA_1RA0LF_0LG1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
