(* BSIM7_12158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48382633628557 ops=30001630 p=12 *)
Lemma bsim_12158_00 : halts (TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_1LC0LF_0LF0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30001646). vm_cast_no_check (eq_refl (Some true)). Qed.
