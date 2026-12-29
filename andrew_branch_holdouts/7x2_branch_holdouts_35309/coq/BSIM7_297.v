(* BSIM7_297.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18864799371 ops=568669 p=12 *)
Lemma bsim_297_00 : halts (TM_from_str "1RB1RD_1RC1RA_1LD1LC_0RB0RE_1RG1LF_0LC---_0LF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 568685). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18864925355 ops=568669 p=12 *)
Lemma bsim_297_01 : halts (TM_from_str "1RB1RD_1RC1RA_1LD1LC_0RB0RE_1RG1LF_0LC---_1LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 568685). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18864799371 ops=568669 p=12 *)
Lemma bsim_297_02 : halts (TM_from_str "1RB1RD_1RC1RA_1LD1LC_0RB0RE_1RG1LF_0LC---_1LF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 568685). vm_cast_no_check (eq_refl (Some true)). Qed.
