(* BSIM7_16706.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16706) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10098439917163 ops=22844170 p=12 *)
Lemma bsim_16706_00 : halts (TM_from_str "1RB1RF_1LC1RB_1LE1LD_0RE0RA_0RB0LE_1RG0RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844186). vm_cast_no_check (eq_refl (Some true)). Qed.
