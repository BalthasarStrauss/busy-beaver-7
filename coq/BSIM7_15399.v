(* BSIM7_15399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184590204987 ops=22730721 p=10 *)
Lemma bsim_15399_00 : halts (TM_from_str "1RB0RE_1RC0LD_1LD---_1RF0LE_1LD1LA_1LG0RG_1RF1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730737). vm_cast_no_check (eq_refl (Some true)). Qed.
