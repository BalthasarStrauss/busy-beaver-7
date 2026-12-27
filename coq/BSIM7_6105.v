(* BSIM7_6105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34939183817120 ops=22830285 p=12 *)
Lemma bsim_6105_00 : halts (TM_from_str "1RB1LF_1LC1RD_1RE1LA_0RG0RC_0RF0LF_1RA0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22830301). vm_cast_no_check (eq_refl (Some true)). Qed.
