(* BSIM7_17787.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184489539287 ops=20229027 p=12 *)
Lemma bsim_17787_00 : halts (TM_from_str "1RB1LB_0LC0LA_0RE1RD_1LA1RG_1RF0RD_---1RC_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20229043). vm_cast_no_check (eq_refl (Some true)). Qed.
