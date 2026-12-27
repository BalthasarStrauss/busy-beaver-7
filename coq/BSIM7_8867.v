(* BSIM7_8867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140665226776758 ops=40857192 p=7 *)
Lemma bsim_8867_00 : halts (TM_from_str "1RB0LF_0LC0RD_1LA0LB_0RE---_1LB0RB_0LG0LC_0RE1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40857208). vm_cast_no_check (eq_refl (Some true)). Qed.
