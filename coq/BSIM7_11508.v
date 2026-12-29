(* BSIM7_11508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275862763609 ops=23042101 p=12 *)
Lemma bsim_11508_00 : halts (TM_from_str "1RB1LG_1LC0RB_1LD0LC_1LE1LD_0LF1LA_0RA1LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23042117). vm_cast_no_check (eq_refl (Some true)). Qed.
