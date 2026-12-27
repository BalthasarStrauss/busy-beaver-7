(* BSIM7_6010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34812976053371 ops=34182862 p=12 *)
Lemma bsim_6010_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RE0LD_1LB1RF_0RD0RA_0LC1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34182878). vm_cast_no_check (eq_refl (Some true)). Qed.
