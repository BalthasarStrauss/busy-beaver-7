(* BSIM7_5629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30157215631279 ops=34161817 p=12 *)
Lemma bsim_5629_00 : halts (TM_from_str "1RB0LG_1LC1RD_0LD0LC_1RE1RB_0RA0LF_1LA0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34161833). vm_cast_no_check (eq_refl (Some true)). Qed.
