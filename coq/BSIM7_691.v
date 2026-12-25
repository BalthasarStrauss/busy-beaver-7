(* BSIM7_691.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57382545030143 ops=28746201 p=12 *)
Lemma bsim_691_00 : halts (TM_from_str "1RB0LB_1LC1RD_1LA1LD_0RE0RF_0RA1LC_0RG1RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28746217). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=289045519302 ops=29028327 p=6 *)
Lemma bsim_691_01 : halts (TM_from_str "1RB0RA_1LC1RA_0RF1LD_0LE0LC_1LF0LD_1LA1LG_---0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29028343). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=95162687202796 ops=29371496 p=12 *)
Lemma bsim_691_02 : halts (TM_from_str "1RB1LG_1LC1RF_1RG0RD_1RF0LE_1LD1LE_---0RC_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29371512). vm_cast_no_check (eq_refl (Some true)). Qed.
