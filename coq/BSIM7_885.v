(* BSIM7_885.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 885) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65128436417 ops=30074142 p=12 *)
Lemma bsim_885_00 : halts (TM_from_str "1RB1RA_0LC0RC_---1LD_1LE1RG_1LF1LD_0RA1LB_0RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30074158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=47019111051871 ops=30254019 p=12 *)
Lemma bsim_885_01 : halts (TM_from_str "1RB0LG_1LC0RF_0LE0LD_1LC0LD_0RA0RG_0LG1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254035). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773906028728 ops=30254025 p=12 *)
Lemma bsim_885_02 : halts (TM_from_str "1RB0LC_1LC0RG_0RC1LD_1LE---_0LF0LD_1LA0RD_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254041). vm_cast_no_check (eq_refl (Some true)). Qed.
