(* BSIM7_18808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45753610419415 ops=24950583 p=12 *)
Lemma bsim_18808_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA1LC_1LB1RE_1RC1RF_0RG1LB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24950599). vm_cast_no_check (eq_refl (Some true)). Qed.
