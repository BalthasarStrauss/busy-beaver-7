(* BSIM7_2312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5006171798577 ops=32255506 p=8 *)
Lemma bsim_2312_00 : halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0LE0LC_0RB1LF_0LD1RD_0RC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32255522). vm_cast_no_check (eq_refl (Some true)). Qed.
