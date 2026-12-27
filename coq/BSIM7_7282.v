(* BSIM7_7282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22903536504172 ops=29487954 p=12 *)
Lemma bsim_7282_00 : halts (TM_from_str "1RB0LG_1RC1RB_1LD0RB_0LE1RE_1LF0RC_0LA0LC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29487970). vm_cast_no_check (eq_refl (Some true)). Qed.
