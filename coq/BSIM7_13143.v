(* BSIM7_13143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54080239145123 ops=23574352 p=12 *)
Lemma bsim_13143_00 : halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0LA1RE_0RG0LB_1RC0RF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23574368). vm_cast_no_check (eq_refl (Some true)). Qed.
