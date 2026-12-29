(* BSIM7_11889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25001441239 ops=32860012 p=8 *)
Lemma bsim_11889_00 : halts (TM_from_str "1RB1RB_1LC0RE_0LD0LC_1LA1LC_1RF1RD_1RA0RG_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32860028). vm_cast_no_check (eq_refl (Some true)). Qed.
