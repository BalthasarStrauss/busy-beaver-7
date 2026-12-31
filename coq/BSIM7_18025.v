(* BSIM7_18025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157186219031475 ops=20306528 p=12 *)
Lemma bsim_18025_00 : halts (TM_from_str "1RB0LC_0LA1RC_1LD1LG_1LE1LD_0LF1LA_0RA1LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
