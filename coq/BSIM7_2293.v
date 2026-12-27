(* BSIM7_2293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160557618229698 ops=31992280 p=12 *)
Lemma bsim_2293_00 : halts (TM_from_str "1RB1LF_1RC1RB_0RD0RF_1LE0RC_1LA---_0RE1RG_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31992296). vm_cast_no_check (eq_refl (Some true)). Qed.
