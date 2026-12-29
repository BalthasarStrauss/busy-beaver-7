(* BSIM7_14172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301545669573 ops=24246707 p=12 *)
Lemma bsim_14172_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0RB_0LE0RE_1LA0LF_1LC0LF_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
