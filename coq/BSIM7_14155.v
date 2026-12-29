(* BSIM7_14155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34574523256 ops=23603164 p=12 *)
Lemma bsim_14155_00 : halts (TM_from_str "1RB1RF_1LC0LE_1LC0LD_1RA1LD_---1RA_1RE0LG_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23603180). vm_cast_no_check (eq_refl (Some true)). Qed.
