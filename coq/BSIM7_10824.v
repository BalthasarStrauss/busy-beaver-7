(* BSIM7_10824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157111513870 ops=45449824 p=11 *)
Lemma bsim_10824_00 : halts (TM_from_str "1RB0LG_0RC1LB_1LD1RF_1RE1RD_1LA1LE_1RC0LB_---1LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 45449840). vm_cast_no_check (eq_refl (Some true)). Qed.
