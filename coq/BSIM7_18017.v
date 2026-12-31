(* BSIM7_18017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195992370502090 ops=20505243 p=12 *)
Lemma bsim_18017_00 : halts (TM_from_str "1RB0LE_1RC1RG_1LD0RF_1RA1LA_0LD1LB_0RA0LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505259). vm_cast_no_check (eq_refl (Some true)). Qed.
