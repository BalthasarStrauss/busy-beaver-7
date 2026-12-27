(* BSIM7_2596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86849262075 ops=28668400 p=12 *)
Lemma bsim_2596_00 : halts (TM_from_str "1RB0LF_0RC1LA_1LD1RB_1LE1LC_1RG0RC_1LC1LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28668416). vm_cast_no_check (eq_refl (Some true)). Qed.
