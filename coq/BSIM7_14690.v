(* BSIM7_14690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46469497726 ops=23956250 p=12 *)
Lemma bsim_14690_00 : halts (TM_from_str "1RB1LG_1LC1RF_1LA1RD_1LA1LE_---0LB_0RB0RC_0LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23956266). vm_cast_no_check (eq_refl (Some true)). Qed.
