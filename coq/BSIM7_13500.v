(* BSIM7_13500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126079306828 ops=22878642 p=9 *)
Lemma bsim_13500_00 : halts (TM_from_str "1RB1LE_0RC---_1LC0RD_1RG0LE_1LF1LA_0LD0LF_0RC1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.
