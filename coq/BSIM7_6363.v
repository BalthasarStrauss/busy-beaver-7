(* BSIM7_6363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179164989199088 ops=37212930 p=12 *)
Lemma bsim_6363_00 : halts (TM_from_str "1RB1LE_1LC1RF_1LD0LC_1RE0LC_1RA0LB_0RD1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37212946). vm_cast_no_check (eq_refl (Some true)). Qed.
