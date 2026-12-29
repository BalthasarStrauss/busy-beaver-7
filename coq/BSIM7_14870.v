(* BSIM7_14870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51434258548 ops=23516782 p=12 *)
Lemma bsim_14870_00 : halts (TM_from_str "1RB1LD_1LC1RF_1LD1LC_0RD0LE_1RA1LA_1RG0RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23516798). vm_cast_no_check (eq_refl (Some true)). Qed.
