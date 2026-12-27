(* BSIM7_11077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91301275016073 ops=29470733 p=12 *)
Lemma bsim_11077_00 : halts (TM_from_str "1RB0RG_1RC0LF_1RD1RA_1RE0LA_0LF---_1LB1LF_1RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29470749). vm_cast_no_check (eq_refl (Some true)). Qed.
