(* BSIM7_14794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=30528436659 ops=25205504 p=6 *)
Lemma bsim_14794_00 : ~ halts (TM_from_str "1RB0RG_1RC1LD_0LB---_1LF1LE_1LF0LF_1RA0LD_0RA1RF") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 25205520). vm_cast_no_check (eq_refl (Some false)). Qed.
