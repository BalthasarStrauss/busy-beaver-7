(* BSIM7_3088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92359215887485 ops=36961652 p=12 *)
Lemma bsim_3088_00 : halts (TM_from_str "1RB---_1LC1RB_0LG0RD_0RA1RE_0RF0RG_1LC1RD_0RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36961668). vm_cast_no_check (eq_refl (Some true)). Qed.
