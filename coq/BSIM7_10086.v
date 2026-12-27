(* BSIM7_10086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43610241154969 ops=23292375 p=12 *)
Lemma bsim_10086_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE1LG_1RB0RF_1LF0LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23292391). vm_cast_no_check (eq_refl (Some true)). Qed.
