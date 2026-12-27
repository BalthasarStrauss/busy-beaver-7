(* BSIM7_3855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131396074732859 ops=30478915 p=12 *)
Lemma bsim_3855_00 : halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_---0LE_1RA1RF_1RE0RC_1LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30478931). vm_cast_no_check (eq_refl (Some true)). Qed.
