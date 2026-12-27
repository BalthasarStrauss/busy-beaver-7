(* BSIM7_5823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63853238245504 ops=33274042 p=12 *)
Lemma bsim_5823_00 : halts (TM_from_str "1RB0LC_0RC0RB_0LD1RB_1LE1LG_0LF1LE_1RB0LA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33274058). vm_cast_no_check (eq_refl (Some true)). Qed.
