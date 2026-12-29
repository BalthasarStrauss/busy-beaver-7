(* BSIM7_12306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76158180468377 ops=26310651 p=8 *)
Lemma bsim_12306_00 : halts (TM_from_str "1RB1RC_1RC1LG_1LD1RD_0RF1LE_1LB0LE_0RC1RA_---1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26310667). vm_cast_no_check (eq_refl (Some true)). Qed.
