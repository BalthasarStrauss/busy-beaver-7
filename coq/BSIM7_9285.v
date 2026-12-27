(* BSIM7_9285.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7136664683613 ops=41661926 p=6 *)
Lemma bsim_9285_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LD1LC_1LE1LD_0LF0LB_1LG1LA_1LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41661942). vm_cast_no_check (eq_refl (Some true)). Qed.
