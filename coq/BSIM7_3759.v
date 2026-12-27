(* BSIM7_3759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923268211789 ops=33194281 p=12 *)
Lemma bsim_3759_00 : halts (TM_from_str "1RB1RE_1LC1RA_---1RD_1LE1LD_1LF0LG_1RA1RB_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
