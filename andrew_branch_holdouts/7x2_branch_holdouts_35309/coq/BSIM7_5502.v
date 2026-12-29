(* BSIM7_5502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=278185407236 ops=88527220 p=6 *)
Lemma bsim_5502_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RF1LD_0LE1LF_1LA0LG_1RB---_1LE1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 88527236). vm_cast_no_check (eq_refl (Some true)). Qed.
