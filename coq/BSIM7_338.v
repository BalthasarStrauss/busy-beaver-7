(* BSIM7_338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3202386828735878 ops=99822141 p=8 *)
Lemma bsim_338_00 : halts (TM_from_str "1RB1RC_1LC0RF_1LD0RA_1RC1LE_0LF---_0LC1LG_1LB0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 99822157). vm_cast_no_check (eq_refl (Some true)). Qed.
