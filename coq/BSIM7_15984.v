(* BSIM7_15984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12118068579775 ops=22844170 p=12 *)
Lemma bsim_15984_00 : halts (TM_from_str "1RB1RF_1LC1RB_0RC1LD_1LE0RA_0RB0LE_1RG0RA_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844186). vm_cast_no_check (eq_refl (Some true)). Qed.
