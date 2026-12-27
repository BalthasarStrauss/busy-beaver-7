(* BSIM7_10808.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10808) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128512367913010 ops=45381147 p=12 *)
Lemma bsim_10808_00 : halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC1LE_0RC0RG_1RE---_0RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45381163). vm_cast_no_check (eq_refl (Some true)). Qed.
