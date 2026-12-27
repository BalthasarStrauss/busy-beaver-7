(* BSIM7_11208.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11208) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28263591094359 ops=46555160 p=8 *)
Lemma bsim_11208_00 : halts (TM_from_str "1RB0LB_1RC0LA_1LB0RD_0RE1RG_1LC1RF_0RG---_1RC1LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46555176). vm_cast_no_check (eq_refl (Some true)). Qed.
