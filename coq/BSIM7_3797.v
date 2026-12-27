(* BSIM7_3797.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27951977061 ops=23028699 p=12 *)
Lemma bsim_3797_00 : halts (TM_from_str "1RB1LC_0LC1RE_1LA0RD_1LB1RC_1RA1RF_---1RG_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23028715). vm_cast_no_check (eq_refl (Some true)). Qed.
