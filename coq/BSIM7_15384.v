(* BSIM7_15384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186782679 ops=21075990 p=12 *)
Lemma bsim_15384_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_1LC---_1RB1LE_1RC0RG_1LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
