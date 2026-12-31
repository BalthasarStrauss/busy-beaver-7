(* BSIM7_18703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25890380803 ops=24315922 p=6 *)
Lemma bsim_18703_00 : halts (TM_from_str "1RB1RD_1LC0LA_0RD1LB_0LB0RE_1RF1LF_1RA0RG_---1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24315938). vm_cast_no_check (eq_refl (Some true)). Qed.
