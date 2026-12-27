(* BSIM7_2083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187179130190020 ops=29840352 p=12 *)
Lemma bsim_2083_00 : halts (TM_from_str "1RB0LA_1RC---_1RD1RC_0RE1RF_0LF0RG_1LA0RB_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29840368). vm_cast_no_check (eq_refl (Some true)). Qed.
