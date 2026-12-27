(* BSIM7_7081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66896511020584 ops=20258934 p=12 *)
Lemma bsim_7081_00 : halts (TM_from_str "1RB0LA_1LC1RF_1RE0RD_1RC0LE_1LA1RG_0RD---_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20258950). vm_cast_no_check (eq_refl (Some true)). Qed.
