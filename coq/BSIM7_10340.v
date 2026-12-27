(* BSIM7_10340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=572598088053160 ops=44061623 p=12 *)
Lemma bsim_10340_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA0LE_1RB0LC_1LF1RD_1LG0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44061639). vm_cast_no_check (eq_refl (Some true)). Qed.
