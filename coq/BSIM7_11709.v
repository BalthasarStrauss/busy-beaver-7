(* BSIM7_11709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468437479820 ops=22844492 p=12 *)
Lemma bsim_11709_00 : halts (TM_from_str "1RB0LG_0LC1RF_1LC0LD_0LE0RD_1LF---_1LA0RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844508). vm_cast_no_check (eq_refl (Some true)). Qed.
