(* BSIM7_1676.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1284047724177 ops=4025344 p=12 *)
Lemma bsim_1676_00 : halts (TM_from_str "1RB0LG_1LC0RF_1RD0LC_1RE0RD_0LA0LB_1RA1RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4025360). vm_cast_no_check (eq_refl (Some true)). Qed.
