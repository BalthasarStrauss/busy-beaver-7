(* BSIM7_14153.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14153) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42517533816337 ops=23015654 p=12 *)
Lemma bsim_14153_00 : halts (TM_from_str "1RB0RD_1RC1RB_0LA1RF_1RE---_1LF1RA_0RE0LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23015670). vm_cast_no_check (eq_refl (Some true)). Qed.
