(* BSIM7_3977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68511557086760 ops=30840853 p=12 *)
Lemma bsim_3977_00 : halts (TM_from_str "1RB0RA_1LC0RG_0LD0LC_1RE0LF_1RE0RB_---1RA_0RA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30840869). vm_cast_no_check (eq_refl (Some true)). Qed.
