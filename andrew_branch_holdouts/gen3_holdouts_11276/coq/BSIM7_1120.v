(* BSIM7_1120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060084109 ops=88783930 p=9 *)
Lemma bsim_1120_00 : halts (TM_from_str "1RB0LC_1LC0RF_0RD1LC_1LB1LE_1LA1RE_1RG0RE_0LG---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88783946). vm_cast_no_check (eq_refl (Some true)). Qed.
