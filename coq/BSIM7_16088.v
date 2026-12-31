(* BSIM7_16088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133448139343219 ops=20118596 p=12 *)
Lemma bsim_16088_00 : halts (TM_from_str "1RB0LF_1LC0RA_0RG1LD_1LE1RE_1LA0LB_1RC---_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20118612). vm_cast_no_check (eq_refl (Some true)). Qed.
