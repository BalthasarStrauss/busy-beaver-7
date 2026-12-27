(* BSIM7_3677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115060986933761 ops=23814045 p=11 *)
Lemma bsim_3677_00 : halts (TM_from_str "1RB1LB_1LC0LB_1RE1RD_0RG1RC_1LF0RF_1RA0LA_---1RB") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 23814061). vm_cast_no_check (eq_refl (Some true)). Qed.
