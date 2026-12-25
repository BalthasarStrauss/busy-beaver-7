(* BSIM7_597.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290451506119 ops=56747622 p=12 *)
Lemma bsim_597_00 : halts (TM_from_str "1RB1RC_1RC1RG_0LD1RE_1LE1LD_1RA0LF_0RB1LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56747638). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211182342551 ops=57332468 p=12 *)
Lemma bsim_597_01 : halts (TM_from_str "1RB0LF_1LC1LB_0RF0LD_0RE1LC_1RA0RF_0RG1RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57332484). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211235492659 ops=57332468 p=12 *)
Lemma bsim_597_02 : halts (TM_from_str "1RB0LF_1LC1LB_0RF1LD_0RD0RE_---0LB_1LD1RG_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57332484). vm_cast_no_check (eq_refl (Some true)). Qed.
