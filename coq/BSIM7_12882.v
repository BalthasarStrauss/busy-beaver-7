(* BSIM7_12882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86913317997191 ops=34505194 p=10 *)
Lemma bsim_12882_00 : halts (TM_from_str "1RB0RG_1RC1RA_1RD0RF_1LE---_1LF1LE_1RB0LE_1LB1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34505210). vm_cast_no_check (eq_refl (Some true)). Qed.
