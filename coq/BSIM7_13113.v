(* BSIM7_13113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760703816773 ops=20760785 p=12 *)
Lemma bsim_13113_00 : halts (TM_from_str "1RB0LA_1RC0RA_1RD1LB_0RE1RF_0LF1RE_1LA0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
