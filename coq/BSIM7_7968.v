(* BSIM7_7968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27672013934117 ops=35067971 p=12 *)
Lemma bsim_7968_00 : halts (TM_from_str "1RB0RB_1RC1LF_0RD1RD_0RE0LA_1RF0RG_1LB0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35067987). vm_cast_no_check (eq_refl (Some true)). Qed.
