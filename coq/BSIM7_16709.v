(* BSIM7_16709.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468484745888 ops=22844480 p=12 *)
Lemma bsim_16709_00 : halts (TM_from_str "1RB---_1RC0LG_0LD1RF_1LD0LE_0LA1LF_1LB0RG_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844496). vm_cast_no_check (eq_refl (Some true)). Qed.
