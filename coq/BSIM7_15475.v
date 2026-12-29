(* BSIM7_15475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26931443568185 ops=22291840 p=12 *)
Lemma bsim_15475_00 : halts (TM_from_str "1RB1RG_1LC1RD_0RF0LD_1RA1LE_0LB0LE_0RD1RC_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22291856). vm_cast_no_check (eq_refl (Some true)). Qed.
