(* BSIM7_1139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65380504502257 ops=21739210 p=12 *)
Lemma bsim_1139_00 : halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1LE0RD_0LC1LA_1LG0RF_1RD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21739226). vm_cast_no_check (eq_refl (Some true)). Qed.
