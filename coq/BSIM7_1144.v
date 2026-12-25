(* BSIM7_1144.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1144) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19039864897089 ops=21953476 p=12 *)
Lemma bsim_1144_00 : halts (TM_from_str "1RB0RF_1LC1RG_1RE0LD_0LC1LD_0LF---_0RA1RA_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21953492). vm_cast_no_check (eq_refl (Some true)). Qed.
