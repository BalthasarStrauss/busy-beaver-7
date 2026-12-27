(* BSIM7_3026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923359591377 ops=33194281 p=12 *)
Lemma bsim_3026_00 : halts (TM_from_str "1RB1RE_1LC0RG_---1RD_1LE1LD_0LF0LB_1RF1RG_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33194297). vm_cast_no_check (eq_refl (Some true)). Qed.
