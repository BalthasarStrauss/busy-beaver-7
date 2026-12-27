(* BSIM7_4672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18225017337 ops=25732342 p=7 *)
Lemma bsim_4672_00 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RG_0LE1RD_1LF0LD_0LC1LB_1RF---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25732358). vm_cast_no_check (eq_refl (Some true)). Qed.
