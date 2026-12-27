(* BSIM7_2552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60610659222551 ops=23418189 p=12 *)
Lemma bsim_2552_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD0RB_1LA0LC_0LF0RF_1LG1LD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23418205). vm_cast_no_check (eq_refl (Some true)). Qed.
