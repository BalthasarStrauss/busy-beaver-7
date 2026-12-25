(* BSIM7_1409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23758006224537 ops=21122360 p=12 *)
Lemma bsim_1409_00 : halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LA0LF_0LD1LG_1RF1LD_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21122376). vm_cast_no_check (eq_refl (Some true)). Qed.
