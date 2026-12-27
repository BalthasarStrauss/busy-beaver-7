(* BSIM7_7949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203961383404368 ops=34610715 p=12 *)
Lemma bsim_7949_00 : halts (TM_from_str "1RB0RC_0LC0LB_1RF0RD_1LE1LG_1LB0RE_1RG---_0RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34610731). vm_cast_no_check (eq_refl (Some true)). Qed.
