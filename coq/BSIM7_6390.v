(* BSIM7_6390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23226862027 ops=22311134 p=10 *)
Lemma bsim_6390_00 : halts (TM_from_str "1RB0LC_1RC0LE_0LD0RD_1RA0LE_0RC1LF_1LG1LB_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.
