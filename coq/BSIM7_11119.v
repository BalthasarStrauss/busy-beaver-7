(* BSIM7_11119.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160521099324094 ops=36114448 p=12 *)
Lemma bsim_11119_00 : halts (TM_from_str "1RB1LA_1RC0LB_0RD0LA_1RE0RA_0RF1RG_1LF1RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36114464). vm_cast_no_check (eq_refl (Some true)). Qed.
