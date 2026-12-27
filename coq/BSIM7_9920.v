(* BSIM7_9920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=263483480551086 ops=43344805 p=8 *)
Lemma bsim_9920_00 : halts (TM_from_str "1RB1LF_0RC0LF_1RD1LD_1RE0RG_0LA0RB_1LB0LD_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43344821). vm_cast_no_check (eq_refl (Some true)). Qed.
