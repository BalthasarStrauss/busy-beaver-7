(* BSIM7_17206.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72094302306 ops=24067277 p=12 *)
Lemma bsim_17206_00 : halts (TM_from_str "1RB1LC_1LC0RD_1RD1LB_0LE1RE_0RA0LF_---1LG_1LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24067293). vm_cast_no_check (eq_refl (Some true)). Qed.
