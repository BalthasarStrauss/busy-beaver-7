(* BSIM7_10963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572256162777 ops=46401230 p=12 *)
Lemma bsim_10963_00 : halts (TM_from_str "1RB0RB_0RC1LE_1RD1RG_1LA0RF_0LB0LE_1RC---_1RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401246). vm_cast_no_check (eq_refl (Some true)). Qed.
