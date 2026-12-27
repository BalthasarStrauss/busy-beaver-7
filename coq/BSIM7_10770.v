(* BSIM7_10770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=226876077699542 ops=45206654 p=12 *)
Lemma bsim_10770_00 : halts (TM_from_str "1RB1RB_1LC0RB_0RF1LD_1LE---_1LF0LE_0LB1LG_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45206670). vm_cast_no_check (eq_refl (Some true)). Qed.
