(* BSIM7_6569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75395990850 ops=31284443 p=8 *)
Lemma bsim_6569_00 : halts (TM_from_str "1RB0RG_1LC0RF_1LA0LD_1LE0LE_0LB---_1LG0RA_0LB1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31284459). vm_cast_no_check (eq_refl (Some true)). Qed.
