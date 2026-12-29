(* BSIM7_13866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60597905059591 ops=20099707 p=8 *)
Lemma bsim_13866_00 : halts (TM_from_str "1RB0LA_1RC0LB_1LD0RF_---0LE_1RF0LB_1RF0RG_0RA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20099723). vm_cast_no_check (eq_refl (Some true)). Qed.
