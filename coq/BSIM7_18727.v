(* BSIM7_18727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31535419045736 ops=24477593 p=12 *)
Lemma bsim_18727_00 : halts (TM_from_str "1RB0LG_0RC0LG_1RD1RC_1RE---_1LF1LE_0RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24477609). vm_cast_no_check (eq_refl (Some true)). Qed.
