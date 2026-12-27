(* BSIM7_4768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48823681691949 ops=22882952 p=8 *)
Lemma bsim_4768_00 : halts (TM_from_str "1RB1RG_0RC0RA_0LD0RB_1LE1LC_1LF0LC_1RC0LC_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22882968). vm_cast_no_check (eq_refl (Some true)). Qed.
