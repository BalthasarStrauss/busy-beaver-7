(* BSIM7_1359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45950606592 ops=22844136 p=10 *)
Lemma bsim_1359_00 : halts (TM_from_str "1RB0LE_1LC1RA_---0RD_1LD1LE_1LF1LA_1RG1LG_0RC0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22844152). vm_cast_no_check (eq_refl (Some true)). Qed.
