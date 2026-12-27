(* BSIM7_7976.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83399809172367 ops=35231354 p=12 *)
Lemma bsim_7976_00 : halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE1RG_1RC1LE_1LD0LF_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35231370). vm_cast_no_check (eq_refl (Some true)). Qed.
