(* BSIM7_6264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19006403257359 ops=21122360 p=12 *)
Lemma bsim_6264_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA0LD_0LE1LG_1LC0LF_1RF1LE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21122376). vm_cast_no_check (eq_refl (Some true)). Qed.
