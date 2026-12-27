(* BSIM7_9608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89350953851922 ops=23888965 p=12 *)
Lemma bsim_9608_00 : halts (TM_from_str "1RB1RG_1LC0RE_1RB0RD_1RF1LE_0LD0LE_1RC0RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23888981). vm_cast_no_check (eq_refl (Some true)). Qed.
