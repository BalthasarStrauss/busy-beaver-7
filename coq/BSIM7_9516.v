(* BSIM7_9516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137893532797429 ops=42622086 p=12 *)
Lemma bsim_9516_00 : halts (TM_from_str "1RB0RB_1LC1RA_1RB1LD_0LE1LF_1LA0LB_0LG1LC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42622102). vm_cast_no_check (eq_refl (Some true)). Qed.
