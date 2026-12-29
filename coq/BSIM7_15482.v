(* BSIM7_15482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67047785902 ops=23015287 p=12 *)
Lemma bsim_15482_00 : halts (TM_from_str "1RB1LA_1RC0RG_1RD1RD_1RE0RF_1RF0RC_1LF0LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23015303). vm_cast_no_check (eq_refl (Some true)). Qed.
