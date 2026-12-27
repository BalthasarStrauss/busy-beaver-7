(* BSIM7_4001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19154015175792 ops=33886491 p=12 *)
Lemma bsim_4001_00 : halts (TM_from_str "1RB1RE_1LC0LA_1LD1LC_1LE1LF_1RA0RA_0LC1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33886507). vm_cast_no_check (eq_refl (Some true)). Qed.
