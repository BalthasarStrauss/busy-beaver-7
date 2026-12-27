(* BSIM7_5831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737544280025 ops=34095373 p=10 *)
Lemma bsim_5831_00 : halts (TM_from_str "1RB1LD_1RC1RC_1RD0RB_1LE0RC_1LF0LD_0LG1LA_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34095389). vm_cast_no_check (eq_refl (Some true)). Qed.
