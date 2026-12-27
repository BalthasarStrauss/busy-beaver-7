(* BSIM7_10410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39366075481915 ops=44443312 p=7 *)
Lemma bsim_10410_00 : halts (TM_from_str "1RB0LE_0RC1RG_0RD0LA_1LE1RF_1LC0LE_1RB0LB_1RC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44443328). vm_cast_no_check (eq_refl (Some true)). Qed.
