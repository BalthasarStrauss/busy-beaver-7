(* BSIM7_9846.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9846) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=247962641342 ops=43119604 p=10 *)
Lemma bsim_9846_00 : halts (TM_from_str "1RB---_1RC0RA_0RD0LF_1RE1RC_1LF0RB_0RA1LG_0LC1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43119620). vm_cast_no_check (eq_refl (Some true)). Qed.
