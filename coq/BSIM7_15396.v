(* BSIM7_15396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142215886876895 ops=22525596 p=12 *)
Lemma bsim_15396_00 : halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_0LE1LF_0RF1LE_1RG0LB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.
