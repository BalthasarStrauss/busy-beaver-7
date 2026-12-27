(* BSIM7_5407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49097348086 ops=28041544 p=11 *)
Lemma bsim_5407_00 : halts (TM_from_str "1RB1LB_1LC1LF_1RD0RA_0LB1RE_0RC0RD_0LB1LG_0RB---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 28041560). vm_cast_no_check (eq_refl (Some true)). Qed.
