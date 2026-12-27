(* BSIM7_4740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53320869206089 ops=35085247 p=12 *)
Lemma bsim_4740_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LD_0RB1RD_1LG0LF_0RE---_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35085263). vm_cast_no_check (eq_refl (Some true)). Qed.
