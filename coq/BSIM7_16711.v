(* BSIM7_16711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468415422552 ops=22844492 p=12 *)
Lemma bsim_16711_00 : halts (TM_from_str "1RB0LG_0LC1RF_1LC0LD_0LE1LF_1LF---_1LA0RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844508). vm_cast_no_check (eq_refl (Some true)). Qed.
