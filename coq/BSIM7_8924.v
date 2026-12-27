(* BSIM7_8924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138068846882 ops=41077558 p=6 *)
Lemma bsim_8924_00 : halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_1LE1RC_1LB0LE_0RB0LC_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41077574). vm_cast_no_check (eq_refl (Some true)). Qed.
