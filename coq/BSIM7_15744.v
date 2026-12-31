(* BSIM7_15744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40683384347660 ops=27317327 p=12 *)
Lemma bsim_15744_00 : halts (TM_from_str "1RB0LF_1LC0RE_1LA0RD_0RB1LD_1RC1RD_0LD1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27317343). vm_cast_no_check (eq_refl (Some true)). Qed.
