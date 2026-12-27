(* BSIM7_6514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29751896177921 ops=23993540 p=12 *)
Lemma bsim_6514_00 : halts (TM_from_str "1RB---_1RC1RD_1LB0RA_1LF1RE_1RF1RB_1RD1LG_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23993556). vm_cast_no_check (eq_refl (Some true)). Qed.
