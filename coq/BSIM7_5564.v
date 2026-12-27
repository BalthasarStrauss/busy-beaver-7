(* BSIM7_5564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17678849832 ops=24867576 p=7 *)
Lemma bsim_5564_00 : halts (TM_from_str "1RB0LE_1RC0RF_0RD0RD_1RE1RA_1LA0LA_0RD1RG_1RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24867592). vm_cast_no_check (eq_refl (Some true)). Qed.
