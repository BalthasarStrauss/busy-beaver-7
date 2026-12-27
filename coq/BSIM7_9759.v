(* BSIM7_9759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177690125324393 ops=42816878 p=12 *)
Lemma bsim_9759_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RB1LD_1LE0LD_0LB0LF_1RG0LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42816894). vm_cast_no_check (eq_refl (Some true)). Qed.
