(* BSIM7_2752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89392129859467 ops=30609552 p=12 *)
Lemma bsim_2752_00 : halts (TM_from_str "1RB---_0RC1RG_1RD1RA_0RE0LE_1LF0LA_0LB0RD_1LF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30609568). vm_cast_no_check (eq_refl (Some true)). Qed.
