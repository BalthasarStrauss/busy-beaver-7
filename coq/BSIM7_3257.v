(* BSIM7_3257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130651811623 ops=32403472 p=12 *)
Lemma bsim_3257_00 : halts (TM_from_str "1RB---_1LC0RG_0RD1LB_1LD0LE_0LF0RF_1LA0LB_0RC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32403488). vm_cast_no_check (eq_refl (Some true)). Qed.
