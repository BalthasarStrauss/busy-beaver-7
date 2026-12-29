(* BSIM7_2291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7883945755068 ops=13199696 p=12 *)
Lemma bsim_2291_00 : halts (TM_from_str "1RB1LA_1LC1RF_0LD0LC_0RE1RB_1RF0LB_0RA1RG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 13199712). vm_cast_no_check (eq_refl (Some true)). Qed.
