(* BSIM7_17005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60970523852 ops=23227616 p=12 *)
Lemma bsim_17005_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA1RD_1RF1LE_0LD1RB_0RB0LG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
