(* BSIM7_16796.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13843282895612 ops=22135641 p=9 *)
Lemma bsim_16796_00 : halts (TM_from_str "1RB1LG_1RC0RA_1LD1RE_1LB0LD_1RF0RD_0LB1RG_0LC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.
