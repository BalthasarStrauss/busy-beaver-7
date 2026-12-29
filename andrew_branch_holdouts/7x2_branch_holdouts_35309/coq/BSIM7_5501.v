(* BSIM7_5501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=278185407236 ops=88527220 p=6 *)
Lemma bsim_5501_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1LB_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 88527236). vm_cast_no_check (eq_refl (Some true)). Qed.
