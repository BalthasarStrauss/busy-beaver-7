(* BSIM7_14487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41677416003 ops=25196919 p=6 *)
Lemma bsim_14487_00 : halts (TM_from_str "1RB1LF_0LC0RB_0RA0LD_1RE---_1LF0LG_1LA0LE_1LF1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25196935). vm_cast_no_check (eq_refl (Some true)). Qed.
