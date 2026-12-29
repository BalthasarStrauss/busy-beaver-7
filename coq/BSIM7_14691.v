(* BSIM7_14691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52528149920 ops=23966478 p=12 *)
Lemma bsim_14691_00 : halts (TM_from_str "1RB1LF_1LC0RA_1RE1LD_1LC0LA_---0RF_0LG1RB_1RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23966494). vm_cast_no_check (eq_refl (Some true)). Qed.
