(* BSIM7_2241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13085027214 ops=11613023 p=6 *)
Lemma bsim_2241_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA1RG_1RA1RC_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 11613039). vm_cast_no_check (eq_refl (Some true)). Qed.
