(* BSIM7_16350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18105840809908 ops=21491137 p=12 *)
Lemma bsim_16350_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LC0LB_1RA0LF_0LG1LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21491153). vm_cast_no_check (eq_refl (Some true)). Qed.
