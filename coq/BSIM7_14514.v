(* BSIM7_14514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35798680702 ops=22562455 p=12 *)
Lemma bsim_14514_00 : halts (TM_from_str "1RB1LE_1LC1LE_0RE1LD_1LC1LG_0LB1RF_1RE0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22562471). vm_cast_no_check (eq_refl (Some true)). Qed.
