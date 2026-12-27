(* BSIM7_9767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=186782829511370 ops=42822871 p=12 *)
Lemma bsim_9767_00 : halts (TM_from_str "1RB1RC_0LC0LD_---0RD_1LE1RB_1LF1RG_1RE0LB_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42822887). vm_cast_no_check (eq_refl (Some true)). Qed.
