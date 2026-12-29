(* BSIM7_3372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15007166051343 ops=30075124 p=12 *)
Lemma bsim_3372_00 : halts (TM_from_str "1RB---_1RC0RA_1RD1RC_1LE0RC_1LF0LF_1RE1LG_0LB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30075140). vm_cast_no_check (eq_refl (Some true)). Qed.
