(* BSIM7_15979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141220959360 ops=22145413 p=12 *)
Lemma bsim_15979_00 : halts (TM_from_str "1RB0LC_1LC1RD_0LD1LB_1RE0LF_0RF---_0RG0RA_1LC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22145429). vm_cast_no_check (eq_refl (Some true)). Qed.
