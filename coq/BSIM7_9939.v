(* BSIM7_9939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=428835676624334 ops=43459737 p=12 *)
Lemma bsim_9939_00 : halts (TM_from_str "1RB1RA_1RC1RG_1LD1RD_0RA0LE_1RA0LF_1LC1RC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43459753). vm_cast_no_check (eq_refl (Some true)). Qed.
