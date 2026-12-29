(* BSIM7_12663.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65539956491701 ops=26689216 p=10 *)
Lemma bsim_12663_00 : halts (TM_from_str "1RB0LB_1LC1RF_1LF0LD_0LE1LG_0RB---_1LA0RF_0LF1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26689232). vm_cast_no_check (eq_refl (Some true)). Qed.
