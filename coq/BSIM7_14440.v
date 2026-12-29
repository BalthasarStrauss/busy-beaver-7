(* BSIM7_14440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27318370714215 ops=22543645 p=12 *)
Lemma bsim_14440_00 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE1RC_1RF1LG_0LA1LF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22543661). vm_cast_no_check (eq_refl (Some true)). Qed.
