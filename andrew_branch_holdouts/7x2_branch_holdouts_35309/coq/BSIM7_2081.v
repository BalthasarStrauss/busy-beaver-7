(* BSIM7_2081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21716699538 ops=8439608 p=12 *)
Lemma bsim_2081_00 : halts (TM_from_str "1RB1RC_1LC0LG_0RD0RA_1LE0RE_1LF0LG_0RA1LD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8439624). vm_cast_no_check (eq_refl (Some true)). Qed.
