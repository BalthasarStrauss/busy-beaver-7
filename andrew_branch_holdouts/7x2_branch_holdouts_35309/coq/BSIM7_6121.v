(* BSIM7_6121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147979509386 ops=89936195 p=8 *)
Lemma bsim_6121_00 : halts (TM_from_str "1RB---_1RC1LB_1RD0RD_1RE1RD_1LF1RC_0RA0LG_1LF0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 89936211). vm_cast_no_check (eq_refl (Some true)). Qed.
