(* BSIM7_3235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586203717073 ops=28661172 p=12 *)
Lemma bsim_3235_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0RF1LG_1RA1LB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
