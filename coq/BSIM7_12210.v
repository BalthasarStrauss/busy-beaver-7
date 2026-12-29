(* BSIM7_12210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737790349918 ops=38273111 p=12 *)
Lemma bsim_12210_00 : halts (TM_from_str "1RB0RD_1RC0LC_1LA0RA_1RA0LE_1LD0LF_0LB1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38273127). vm_cast_no_check (eq_refl (Some true)). Qed.
