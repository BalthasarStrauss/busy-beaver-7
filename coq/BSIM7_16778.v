(* BSIM7_16778.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20293402022222 ops=20254255 p=12 *)
Lemma bsim_16778_00 : halts (TM_from_str "1RB0RF_0RC1RF_1RD0RG_1LE1LA_1LF0LE_1RA0LE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20254271). vm_cast_no_check (eq_refl (Some true)). Qed.
