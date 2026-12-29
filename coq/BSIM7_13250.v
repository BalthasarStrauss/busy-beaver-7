(* BSIM7_13250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81713508305003 ops=38504259 p=10 *)
Lemma bsim_13250_00 : halts (TM_from_str "1RB0LC_1RC0RE_0RD0LG_1RE---_0RF0RA_1LF1LG_0LC1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38504275). vm_cast_no_check (eq_refl (Some true)). Qed.
