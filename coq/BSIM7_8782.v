(* BSIM7_8782.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8782) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112588509256371 ops=40496525 p=8 *)
Lemma bsim_8782_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RE1LD_0LC1RA_1LF0RA_---1LB_0RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496541). vm_cast_no_check (eq_refl (Some true)). Qed.
