(* BSIM7_18471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16611931767545 ops=23396307 p=9 *)
Lemma bsim_18471_00 : halts (TM_from_str "1RB0RD_1RC0RB_1LD0RA_0LE1LC_1LF0LG_1LA0LE_1RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23396323). vm_cast_no_check (eq_refl (Some true)). Qed.
