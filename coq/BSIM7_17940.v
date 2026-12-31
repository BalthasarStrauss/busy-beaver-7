(* BSIM7_17940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42705665507581 ops=21085942 p=12 *)
Lemma bsim_17940_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LG1LD_0LE---_1LF1LB_1RA1LB_1LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21085958). vm_cast_no_check (eq_refl (Some true)). Qed.
