(* BSIM7_16619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108122170677 ops=22478878 p=12 *)
Lemma bsim_16619_00 : halts (TM_from_str "1RB1LE_1LC1RE_0LD0LB_1LA0LF_0RB1RF_0LG0RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22478894). vm_cast_no_check (eq_refl (Some true)). Qed.
