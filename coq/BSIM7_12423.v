(* BSIM7_12423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43267721843895 ops=20244680 p=12 *)
Lemma bsim_12423_00 : halts (TM_from_str "1RB1RC_1LC1RC_1LD0RA_---0LE_1LF0RF_0LA0LG_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20244696). vm_cast_no_check (eq_refl (Some true)). Qed.
