(* BSIM7_13179.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13179) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29508846778 ops=29217793 p=12 *)
Lemma bsim_13179_00 : halts (TM_from_str "1RB---_0RC1LF_1LD1RG_0LE0RD_1LA0LC_1LC1LB_1RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29217809). vm_cast_no_check (eq_refl (Some true)). Qed.
