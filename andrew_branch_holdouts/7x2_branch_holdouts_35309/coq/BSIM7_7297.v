(* BSIM7_7297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1369720658725990 ops=270422664 p=12 *)
Lemma bsim_7297_00 : halts (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1RE0RG_1LA0LE_0RE---_0RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 270422680). vm_cast_no_check (eq_refl (Some true)). Qed.
