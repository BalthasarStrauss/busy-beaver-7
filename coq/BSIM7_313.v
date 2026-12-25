(* BSIM7_313.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91581105567468 ops=48576122 p=4 *)
Lemma bsim_313_00 : halts (TM_from_str "1RB0LE_0RC0LC_1RD1RE_1LB1RG_1RA0LF_0LE1LE_0RB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 48576138). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=598157286674 ops=48900997 p=12 *)
Lemma bsim_313_01 : halts (TM_from_str "1RB1RC_0RC1LD_0LD1RC_1LE0RA_1LA0LF_0LG---_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48901013). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=550822070571544 ops=55307638 p=12 *)
Lemma bsim_313_02 : halts (TM_from_str "1RB0RG_1LC0LC_1RD0LB_1RE0LD_0RF---_1RA1RF_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55307654). vm_cast_no_check (eq_refl (Some true)). Qed.
