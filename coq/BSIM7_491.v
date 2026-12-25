(* BSIM7_491.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 491) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3439331669539 ops=48155637 p=12 *)
Lemma bsim_491_00 : halts (TM_from_str "1RB1LA_1LC1RG_0LF0LD_0LE0RF_0LB0LG_1RG---_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48155653). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76444514751975 ops=49316660 p=12 *)
Lemma bsim_491_01 : halts (TM_from_str "1RB0LD_0RC1LE_1RD---_1LA1LD_0RG1RF_1RE0RE_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49316676). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=134673416081913 ops=53414666 p=10 *)
Lemma bsim_491_02 : halts (TM_from_str "1RB1RA_1LC0RD_1RE1LD_1LC0LC_0RG0RF_---0RA_1RA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 53414682). vm_cast_no_check (eq_refl (Some true)). Qed.
