(* BSIM7_10191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120175425219249 ops=40774305 p=10 *)
Lemma bsim_10191_00 : halts (TM_from_str "1RB0LE_0RC0RB_1LD1LA_1RC1LD_1LF0RC_1RB1LG_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40774321). vm_cast_no_check (eq_refl (Some true)). Qed.
