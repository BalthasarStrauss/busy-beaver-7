(* BSIM7_18302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157185989217649 ops=22525596 p=12 *)
Lemma bsim_18302_00 : halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_0LE1LF_0RF1LE_1RA0LB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.
