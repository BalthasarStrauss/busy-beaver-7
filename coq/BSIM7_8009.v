(* BSIM7_8009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10098421941153 ops=22844170 p=12 *)
Lemma bsim_8009_00 : halts (TM_from_str "1RB1RF_1LC1RD_0RD0LC_1LE1RD_1LC1LF_1RG0RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844186). vm_cast_no_check (eq_refl (Some true)). Qed.
