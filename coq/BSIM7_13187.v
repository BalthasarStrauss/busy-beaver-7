(* BSIM7_13187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187179130190020 ops=29840352 p=12 *)
Lemma bsim_13187_00 : halts (TM_from_str "1RB0LA_1RC1RF_1RD1RC_0RE1RF_0LF0RB_1LA0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29840368). vm_cast_no_check (eq_refl (Some true)). Qed.
