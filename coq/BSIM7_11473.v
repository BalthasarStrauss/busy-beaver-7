(* BSIM7_11473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50693056717 ops=47474621 p=6 *)
Lemma bsim_11473_00 : halts (TM_from_str "1RB0LF_1RC1RA_0LD0RC_0RA1RE_1LA1LB_1LG1LE_---1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 47474637). vm_cast_no_check (eq_refl (Some true)). Qed.
