(* BSIM7_4575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813056440 ops=54157941 p=12 *)
Lemma bsim_4575_00 : halts (TM_from_str "1RB0LC_0RC---_1RD1LC_1RE0RF_1LA0RG_0LD1RF_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54157957). vm_cast_no_check (eq_refl (Some true)). Qed.
