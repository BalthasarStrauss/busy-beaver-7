(* BSIM7_3030.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3030) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81221120707557 ops=33738733 p=10 *)
Lemma bsim_3030_00 : halts (TM_from_str "1RB0LA_1LC0RB_0RD1LD_1LE0LG_0LF0LB_1LA0LD_0RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33738749). vm_cast_no_check (eq_refl (Some true)). Qed.
