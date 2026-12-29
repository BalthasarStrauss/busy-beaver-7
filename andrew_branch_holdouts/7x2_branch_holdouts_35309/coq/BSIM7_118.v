(* BSIM7_118.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086738 ops=447535 p=12 *)
Lemma bsim_118_00 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RF0RC_1RB0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447551). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086738 ops=447535 p=12 *)
Lemma bsim_118_01 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RG0LF_1RD---_1RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447551). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086759 ops=447536 p=12 *)
Lemma bsim_118_02 : halts (TM_from_str "1RB0RG_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447552). vm_cast_no_check (eq_refl (Some true)). Qed.
