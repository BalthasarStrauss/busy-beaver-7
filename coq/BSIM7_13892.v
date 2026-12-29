(* BSIM7_13892.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13892) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59429745458 ops=22391892 p=12 *)
Lemma bsim_13892_00 : halts (TM_from_str "1RB1LF_0LC1LC_1LA1RD_0LE1RA_1RG1LB_---0LG_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22391908). vm_cast_no_check (eq_refl (Some true)). Qed.
