(* BSIM7_10503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=449613360452606 ops=44736299 p=10 *)
Lemma bsim_10503_00 : halts (TM_from_str "1RB1LA_1LC0RG_0RC0LD_1LE---_0LF0LC_1RF1LB_1LG0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 44736315). vm_cast_no_check (eq_refl (Some true)). Qed.
