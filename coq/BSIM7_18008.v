(* BSIM7_18008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10483195323896 ops=21471847 p=12 *)
Lemma bsim_18008_00 : halts (TM_from_str "1RB0RA_0LC0RA_1LD1RC_0RE1LB_1LG1LF_0LE---_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21471863). vm_cast_no_check (eq_refl (Some true)). Qed.
