(* BSIM7_9480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163550254373 ops=42570279 p=12 *)
Lemma bsim_9480_00 : halts (TM_from_str "1RB0LG_1LC0RF_0LE0RD_1LA1LB_1LD1RB_1RB0RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.
