(* BSIM7_3809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28461889048727 ops=24573753 p=12 *)
Lemma bsim_3809_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LF0LD_0RE1LG_0LC0RD_1RA1LE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24573769). vm_cast_no_check (eq_refl (Some true)). Qed.
