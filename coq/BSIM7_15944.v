(* BSIM7_15944.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56550454042466 ops=27813389 p=10 *)
Lemma bsim_15944_00 : halts (TM_from_str "1RB1LA_1RC0RA_1LD0RF_1RA0LE_1LD0LE_0RC1RG_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27813405). vm_cast_no_check (eq_refl (Some true)). Qed.
