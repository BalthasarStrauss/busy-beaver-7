(* BSIM7_14014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23475756485672 ops=23417355 p=12 *)
Lemma bsim_14014_00 : halts (TM_from_str "1RB---_0LC0LD_1RE1LA_1RF1LE_1LB1LD_0RG0RF_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417371). vm_cast_no_check (eq_refl (Some true)). Qed.
