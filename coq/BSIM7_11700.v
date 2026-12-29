(* BSIM7_11700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3570784924577 ops=22233146 p=12 *)
Lemma bsim_11700_00 : halts (TM_from_str "1RB---_0LC0LF_0LD1LC_1LE1LG_1RF1LB_0RG1RF_0LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22233162). vm_cast_no_check (eq_refl (Some true)). Qed.
