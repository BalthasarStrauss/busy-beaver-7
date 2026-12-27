(* BSIM7_6064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152709954130354 ops=37429702 p=12 *)
Lemma bsim_6064_00 : halts (TM_from_str "1RB1RE_1LC0RA_1LE1LD_1LC1LG_1RF1RA_0RA1RF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37429718). vm_cast_no_check (eq_refl (Some true)). Qed.
