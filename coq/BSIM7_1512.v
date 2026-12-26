(* BSIM7_1512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648577641743 ops=24460637 p=12 *)
Lemma bsim_1512_00 : halts (TM_from_str "1RB0RG_1LC0RB_0LE0LD_0RA---_1RD0LF_1LC1LB_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24460653). vm_cast_no_check (eq_refl (Some true)). Qed.
