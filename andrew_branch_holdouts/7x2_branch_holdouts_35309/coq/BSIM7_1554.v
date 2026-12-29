(* BSIM7_1554.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=453619151663 ops=2945432 p=12 *)
Lemma bsim_1554_00 : halts (TM_from_str "1RB0RC_1RC1RA_1RD0LF_1RE1LG_1RF0RD_1LC1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2945448). vm_cast_no_check (eq_refl (Some true)). Qed.
