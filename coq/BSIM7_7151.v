(* BSIM7_7151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27062597478190 ops=28006396 p=12 *)
Lemma bsim_7151_00 : halts (TM_from_str "1RB1RA_1RC0RA_0RD0LA_1LE1RG_0LF0LE_1LA1LE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28006412). vm_cast_no_check (eq_refl (Some true)). Qed.
