(* BSIM7_11634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=287771227294456 ops=42790408 p=12 *)
Lemma bsim_11634_00 : halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_0LE1LD_1RA1LF_0LG0RC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42790424). vm_cast_no_check (eq_refl (Some true)). Qed.
