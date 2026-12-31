(* BSIM7_16201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8718320267387 ops=20814176 p=12 *)
Lemma bsim_16201_00 : halts (TM_from_str "1RB0RG_1RC1RF_1LD0LE_0RF0LC_1RC1LD_1LB1RA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20814192). vm_cast_no_check (eq_refl (Some true)). Qed.
