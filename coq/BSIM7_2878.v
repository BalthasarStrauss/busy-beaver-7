(* BSIM7_2878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81032510909400 ops=35942118 p=12 *)
Lemma bsim_2878_00 : halts (TM_from_str "1RB0LA_1RC0RF_0RD1RB_1LE0RE_0LF---_1RA1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35942134). vm_cast_no_check (eq_refl (Some true)). Qed.
