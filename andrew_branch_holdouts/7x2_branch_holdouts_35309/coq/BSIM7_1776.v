(* BSIM7_1776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2410358066799 ops=5596519 p=10 *)
Lemma bsim_1776_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LE_0RC1RF_0LC0RG_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 5596535). vm_cast_no_check (eq_refl (Some true)). Qed.
