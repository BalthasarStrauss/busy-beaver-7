(* BSIM7_12598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2424683156607 ops=40916415 p=7 *)
Lemma bsim_12598_00 : halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1LE0RG_0LC0LG_1RD0RB_1LA1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40916431). vm_cast_no_check (eq_refl (Some true)). Qed.
