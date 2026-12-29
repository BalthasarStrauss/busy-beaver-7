(* BSIM7_14000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=261921752765 ops=23322665 p=12 *)
Lemma bsim_14000_00 : halts (TM_from_str "1RB1RG_1LC0LE_0RG0LD_1LA0RA_1LB0RF_1RE0RD_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23322681). vm_cast_no_check (eq_refl (Some true)). Qed.
