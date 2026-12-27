(* BSIM7_9464.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9464) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151561189973 ops=42522800 p=12 *)
Lemma bsim_9464_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RF1LD_1LE0LB_1RF0RA_1RG1RE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42522816). vm_cast_no_check (eq_refl (Some true)). Qed.
