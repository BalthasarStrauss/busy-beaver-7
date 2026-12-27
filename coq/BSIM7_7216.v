(* BSIM7_7216.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7216) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19223351403186 ops=20826230 p=12 *)
Lemma bsim_7216_00 : halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LC0LF_1RC0RG_1LD0LB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20826246). vm_cast_no_check (eq_refl (Some true)). Qed.
