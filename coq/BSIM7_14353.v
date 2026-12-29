(* BSIM7_14353.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14353) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632995 ops=24246707 p=12 *)
Lemma bsim_14353_00 : halts (TM_from_str "1RB0RB_1RC1LG_1LD0RB_0LE0RE_1LB0LF_1LC0LF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.
