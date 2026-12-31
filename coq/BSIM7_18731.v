(* BSIM7_18731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19745350649 ops=24486672 p=6 *)
Lemma bsim_18731_00 : halts (TM_from_str "1RB1RE_1LC0RF_1LD0LB_0RA0LF_0RB0RD_0LD0RG_---1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24486688). vm_cast_no_check (eq_refl (Some true)). Qed.
