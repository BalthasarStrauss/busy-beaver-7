(* BSIM7_8197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737765201158 ops=38338860 p=12 *)
Lemma bsim_8197_00 : halts (TM_from_str "1RB1LA_1LC0RA_0RF1RD_---1LE_0LB1LF_1LC0LG_1LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38338876). vm_cast_no_check (eq_refl (Some true)). Qed.
