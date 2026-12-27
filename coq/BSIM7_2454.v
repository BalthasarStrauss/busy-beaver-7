(* BSIM7_2454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42893993027567 ops=33878334 p=12 *)
Lemma bsim_2454_00 : halts (TM_from_str "1RB1RA_1LC0RA_1RE1LD_0LB1LF_---1RA_1LG0RC_0LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33878350). vm_cast_no_check (eq_refl (Some true)). Qed.
