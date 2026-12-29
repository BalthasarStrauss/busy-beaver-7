(* BSIM7_12038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923298671062 ops=33065193 p=12 *)
Lemma bsim_12038_00 : halts (TM_from_str "1RB1RA_1RC1RF_1LD0RG_---1RE_1LF1LE_0LA0LC_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
