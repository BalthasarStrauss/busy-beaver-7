(* BSIM7_9105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56887721267630 ops=24888136 p=12 *)
Lemma bsim_9105_00 : halts (TM_from_str "1RB1RG_1LC0RA_1RD0LC_0RE1RA_0RF1RA_0LF1LC_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24888152). vm_cast_no_check (eq_refl (Some true)). Qed.
