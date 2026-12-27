(* BSIM7_8744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821425625943 ops=40496489 p=8 *)
Lemma bsim_8744_00 : halts (TM_from_str "1RB0LC_1LC1RE_1RD1LC_0RA1LA_0RG0RF_1LD1RE_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
