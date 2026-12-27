(* BSIM7_8439.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8439) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116703388129151 ops=39758311 p=12 *)
Lemma bsim_8439_00 : halts (TM_from_str "1RB0RF_1LC1LD_0LD0LB_1RE1LB_1RA0RD_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39758327). vm_cast_no_check (eq_refl (Some true)). Qed.
