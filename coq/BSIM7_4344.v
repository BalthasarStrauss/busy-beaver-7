(* BSIM7_4344.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4344) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22078183152906 ops=30455835 p=12 *)
Lemma bsim_4344_00 : halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1RE1LF_0RG0LF_0LD1LC_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30455851). vm_cast_no_check (eq_refl (Some true)). Qed.
