(* BSIM7_16806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10661738835791 ops=22600836 p=12 *)
Lemma bsim_16806_00 : halts (TM_from_str "1RB1LC_1LA1RE_0LD1LF_1LB1LG_1RA0RB_1RF1LA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22600852). vm_cast_no_check (eq_refl (Some true)). Qed.
