(* BSIM7_11384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76433069670173 ops=47172070 p=12 *)
Lemma bsim_11384_00 : halts (TM_from_str "1RB1LF_0RC0LA_1LD1RE_1RC1RF_1RC0RD_1RG1LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47172086). vm_cast_no_check (eq_refl (Some true)). Qed.
