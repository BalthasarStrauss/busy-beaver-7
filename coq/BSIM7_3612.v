(* BSIM7_3612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154901438683185 ops=39602565 p=6 *)
Lemma bsim_3612_00 : halts (TM_from_str "1RB0LG_1RC0RD_1LD1RG_0RF0LE_0LF0LC_0RA1LF_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 39602581). vm_cast_no_check (eq_refl (Some true)). Qed.
