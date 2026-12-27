(* BSIM7_6983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127210405976 ops=27627484 p=12 *)
Lemma bsim_6983_00 : halts (TM_from_str "1RB0LB_1LC---_0LG0RD_0LE1RE_0RF1RG_1RC0RA_1LF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27627500). vm_cast_no_check (eq_refl (Some true)). Qed.
