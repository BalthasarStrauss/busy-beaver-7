(* BSIM7_15445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35556787312262 ops=26536594 p=12 *)
Lemma bsim_15445_00 : halts (TM_from_str "1RB0RC_1LA1RB_1RF1RD_1LE0LF_0LC0LE_0RB1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26536610). vm_cast_no_check (eq_refl (Some true)). Qed.
