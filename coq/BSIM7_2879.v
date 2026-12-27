(* BSIM7_2879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81032510909400 ops=35942118 p=12 *)
Lemma bsim_2879_00 : halts (TM_from_str "1RB0LA_1RC0RF_0RD1RB_1LE0RG_0LF0LE_1RA1LE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35942134). vm_cast_no_check (eq_refl (Some true)). Qed.
