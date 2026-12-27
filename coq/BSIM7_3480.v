(* BSIM7_3480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48446126613 ops=22164406 p=12 *)
Lemma bsim_3480_00 : halts (TM_from_str "1RB1RC_0RC1LA_0LD0LF_0RE1LC_1RF---_1LD0RG_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22164422). vm_cast_no_check (eq_refl (Some true)). Qed.
