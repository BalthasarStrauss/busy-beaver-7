(* BSIM7_4857.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4857) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44692625858691 ops=32670338 p=12 *)
Lemma bsim_4857_00 : halts (TM_from_str "1RB1RG_1LC1LD_1RE0RB_1LB0RA_---1RF_0RA0LC_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32670354). vm_cast_no_check (eq_refl (Some true)). Qed.
