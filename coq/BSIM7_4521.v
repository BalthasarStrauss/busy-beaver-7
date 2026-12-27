(* BSIM7_4521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745841306 ops=21075677 p=12 *)
Lemma bsim_4521_00 : halts (TM_from_str "1RB1LE_0LC0LE_1LD1RC_1RA1LB_0LG0LF_1RF0RC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.
