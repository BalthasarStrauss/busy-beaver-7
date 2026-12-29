(* BSIM7_15536.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15536) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104791367276116 ops=26738369 p=7 *)
Lemma bsim_15536_00 : halts (TM_from_str "1RB0LD_1RC1LB_1RD0RA_1RE0RG_0LF0RD_---0LB_1LE1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26738385). vm_cast_no_check (eq_refl (Some true)). Qed.
