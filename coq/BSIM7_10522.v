(* BSIM7_10522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4965074778181 ops=44808295 p=12 *)
Lemma bsim_10522_00 : halts (TM_from_str "1RB0RA_1LC0RF_1RD0LB_1RB1LE_0RB0LF_1RA0LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44808311). vm_cast_no_check (eq_refl (Some true)). Qed.
