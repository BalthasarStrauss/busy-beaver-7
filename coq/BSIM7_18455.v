(* BSIM7_18455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=261913606192 ops=23322665 p=12 *)
Lemma bsim_18455_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RE0LD_1LA0RG_1LB0RF_1RE0RD_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322681). vm_cast_no_check (eq_refl (Some true)). Qed.
