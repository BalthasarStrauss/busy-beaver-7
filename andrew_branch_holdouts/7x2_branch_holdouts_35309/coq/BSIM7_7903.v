(* BSIM7_7903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18417417488 ops=830098133 p=6 *)
Lemma bsim_7903_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RE0RD_1RF0RB_1RA1RG_0RB0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 830098149). vm_cast_no_check (eq_refl (Some true)). Qed.
