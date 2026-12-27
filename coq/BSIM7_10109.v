(* BSIM7_10109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89223276935535 ops=27554685 p=8 *)
Lemma bsim_10109_00 : halts (TM_from_str "1RB0LE_1RC1RG_0RD0LD_1LE1LA_1RF0LD_0RE1RD_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27554701). vm_cast_no_check (eq_refl (Some true)). Qed.
