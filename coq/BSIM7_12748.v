(* BSIM7_12748.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12748) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75320242415 ops=37146701 p=12 *)
Lemma bsim_12748_00 : halts (TM_from_str "1RB0LB_1LC1LF_---0RD_1LA1LE_1LD0RG_0LD1RF_0LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37146717). vm_cast_no_check (eq_refl (Some true)). Qed.
