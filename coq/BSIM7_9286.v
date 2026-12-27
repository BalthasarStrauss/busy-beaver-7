(* BSIM7_9286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93228170691443 ops=41664605 p=8 *)
Lemma bsim_9286_00 : halts (TM_from_str "1RB0LA_1RC0LB_0RD1RF_1LE1RD_1LF0RG_---1LG_0RG1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41664621). vm_cast_no_check (eq_refl (Some true)). Qed.
