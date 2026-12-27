(* BSIM7_7199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1483833638550 ops=35210917 p=6 *)
Lemma bsim_7199_00 : halts (TM_from_str "1RB0LE_0RC0RF_1LD0LA_1LA0RB_0LD1LB_1RG0RA_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35210933). vm_cast_no_check (eq_refl (Some true)). Qed.
