(* BSIM7_14284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735433713535 ops=24826835 p=12 *)
Lemma bsim_14284_00 : halts (TM_from_str "1RB0RA_1RC0LE_0RD0LD_1RE1RG_1LB1RF_0LB---_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
