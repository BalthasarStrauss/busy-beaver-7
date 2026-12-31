(* BSIM7_16337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37934188239667 ops=21415870 p=10 *)
Lemma bsim_16337_00 : halts (TM_from_str "1RB1RE_0RC1RD_1LA1RF_0LA---_1RC0LF_0RG1LG_1RB0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21415886). vm_cast_no_check (eq_refl (Some true)). Qed.
