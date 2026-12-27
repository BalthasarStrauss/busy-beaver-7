(* BSIM7_2051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22903396266354 ops=29464988 p=12 *)
Lemma bsim_2051_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LE1RD_1LF1RC_0RD0LD_0LG0LB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29465004). vm_cast_no_check (eq_refl (Some true)). Qed.
