(* BSIM7_15875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8158734375687 ops=23464731 p=8 *)
Lemma bsim_15875_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RF1LD_1RC0LE_0RC1LE_---0RA_1RE0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23464747). vm_cast_no_check (eq_refl (Some true)). Qed.
