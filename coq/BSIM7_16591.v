(* BSIM7_16591.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16591) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38082667638 ops=22352503 p=3 *)
Lemma bsim_16591_00 : halts (TM_from_str "1RB---_1LC0RE_1LF0RD_1LG1LA_0RF0LD_1RG0LB_1LE0RF") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 22352519). vm_cast_no_check (eq_refl (Some true)). Qed.
