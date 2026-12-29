(* BSIM7_12999.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12999) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147525654067139 ops=25911128 p=12 *)
Lemma bsim_12999_00 : halts (TM_from_str "1RB0LE_1LC1RC_1LD0RB_0LA1LA_0RC0LF_1LG1RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25911144). vm_cast_no_check (eq_refl (Some true)). Qed.
