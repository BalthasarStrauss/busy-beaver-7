(* BSIM7_14063.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14063) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115853592742148 ops=22417069 p=10 *)
Lemma bsim_14063_00 : halts (TM_from_str "1RB0RG_1RC0LE_0RD---_1LA1RF_0LB1LE_1RA0LA_1LF0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22417085). vm_cast_no_check (eq_refl (Some true)). Qed.
