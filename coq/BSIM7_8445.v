(* BSIM7_8445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3811151626434 ops=39802468 p=12 *)
Lemma bsim_8445_00 : halts (TM_from_str "1RB1RC_0LC0RD_0RA1LB_1RE1LF_1RB0RC_0LG---_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39802484). vm_cast_no_check (eq_refl (Some true)). Qed.
