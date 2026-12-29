(* BSIM7_7461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28895600264 ops=347157077 p=12 *)
Lemma bsim_7461_00 : halts (TM_from_str "1RB1LB_1LC0RB_0LD0RA_1RA1LE_0RC0LF_0LD0LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 347157093). vm_cast_no_check (eq_refl (Some true)). Qed.
