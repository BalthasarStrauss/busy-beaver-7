(* BSIM7_1577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118654592072 ops=3169650 p=12 *)
Lemma bsim_1577_00 : halts (TM_from_str "1RB1RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3169666). vm_cast_no_check (eq_refl (Some true)). Qed.
