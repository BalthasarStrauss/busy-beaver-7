(* BSIM7_13382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57943590956490 ops=30453886 p=12 *)
Lemma bsim_13382_00 : halts (TM_from_str "1RB---_1LC0RA_1RE0RD_0LF0RE_0RF1RE_1LG0RB_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30453902). vm_cast_no_check (eq_refl (Some true)). Qed.
