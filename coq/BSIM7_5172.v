(* BSIM7_5172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65637489090 ops=31304397 p=12 *)
Lemma bsim_5172_00 : halts (TM_from_str "1RB1LC_1RC0LG_1LA1RD_0RF1LE_1RG0LF_1LC1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304413). vm_cast_no_check (eq_refl (Some true)). Qed.
