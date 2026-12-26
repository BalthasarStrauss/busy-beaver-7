(* BSIM7_1513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19535194301879 ops=24476527 p=12 *)
Lemma bsim_1513_00 : halts (TM_from_str "1RB---_1LB1RC_0LG0RD_0RB1RE_1RA1LF_0LE0LF_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
