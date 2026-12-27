(* BSIM7_4200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35038981258403 ops=25891546 p=12 *)
Lemma bsim_4200_00 : halts (TM_from_str "1RB1LE_0LB1RC_0RD1RF_1LE1RA_0LA0LE_0RF0LG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25891562). vm_cast_no_check (eq_refl (Some true)). Qed.
