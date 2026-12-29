(* BSIM7_12099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468437480050 ops=22844492 p=12 *)
Lemma bsim_12099_00 : halts (TM_from_str "1RB0LC_0LC1RF_1LC0LD_1LE1LF_1RC---_1LA0RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844508). vm_cast_no_check (eq_refl (Some true)). Qed.
