(* BSIM7_7667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2559335759375319 ops=457959076 p=9 *)
Lemma bsim_7667_00 : halts (TM_from_str "1RB0RF_1LC0LD_0LE1LD_1LC0LD_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 457959092). vm_cast_no_check (eq_refl (Some true)). Qed.
