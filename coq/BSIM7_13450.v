(* BSIM7_13450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120721248833 ops=40843039 p=12 *)
Lemma bsim_13450_00 : halts (TM_from_str "1RB---_0LC0RD_1LE1LA_0RB1RB_0LF1LG_1RA1RC_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40843055). vm_cast_no_check (eq_refl (Some true)). Qed.
