(* BSIM7_8757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821425625982 ops=40496489 p=8 *)
Lemma bsim_8757_00 : halts (TM_from_str "1RB0LF_1LC1RG_0RA1RD_1RE1LD_---1LA_1RC1LD_1RD0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
