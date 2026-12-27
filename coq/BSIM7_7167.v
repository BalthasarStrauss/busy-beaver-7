(* BSIM7_7167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82283433386518 ops=30254028 p=12 *)
Lemma bsim_7167_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_0LF1RF_1RG---_1LB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254044). vm_cast_no_check (eq_refl (Some true)). Qed.
