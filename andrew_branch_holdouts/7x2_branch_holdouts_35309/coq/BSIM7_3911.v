(* BSIM7_3911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84050988380720 ops=35243891 p=12 *)
Lemma bsim_3911_00 : halts (TM_from_str "1RB1LG_1LC0LE_1RB0RD_1RF1LB_0LA1LD_0RE0RF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243907). vm_cast_no_check (eq_refl (Some true)). Qed.
