(* BSIM7_517.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50770075738 ops=981608 p=12 *)
Lemma bsim_517_00 : halts (TM_from_str "1RB---_1LC1RA_1LF1RD_1RG0RE_0RB0LC_1LD0LF_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 981624). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50769355844 ops=981608 p=12 *)
Lemma bsim_517_01 : halts (TM_from_str "1RB---_1LC1RA_1LF1RD_1RG0RE_0RB0LC_1LD0LF_0RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 981624). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76155884874 ops=993649 p=12 *)
Lemma bsim_517_02 : halts (TM_from_str "1RB0LF_0RC0LC_1LD1RE_1RE1LA_1LB0RE_0LG---_1RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 993665). vm_cast_no_check (eq_refl (Some true)). Qed.
