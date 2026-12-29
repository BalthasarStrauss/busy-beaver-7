(* BSIM7_14171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735448999183 ops=24246707 p=12 *)
Lemma bsim_14171_00 : halts (TM_from_str "1RB0RB_1LC1LF_1LA0RD_1RC1LE_0RC---_0RG0LG_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
