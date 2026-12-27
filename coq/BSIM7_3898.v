(* BSIM7_3898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37618593076 ops=21043420 p=12 *)
Lemma bsim_3898_00 : halts (TM_from_str "1RB0RF_0RC0LE_1LC0LD_1RA1LF_0RD1LB_0LE1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21043436). vm_cast_no_check (eq_refl (Some true)). Qed.
