(* BSIM7_866.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88457481745930 ops=22636680 p=10 *)
Lemma bsim_866_00 : halts (TM_from_str "1RB0RE_0RC1RG_1RD---_1LE0RC_1RF0LD_0RA0LG_0LD1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22636696). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70368853245725 ops=22730682 p=10 *)
Lemma bsim_866_01 : halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LA0RE_1LA0LA_1LF1RB_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70368870023523 ops=22730682 p=10 *)
Lemma bsim_866_02 : halts (TM_from_str "1RB0LF_1RC0RA_0LC1RD_1RE---_1LA0RF_0RG0LA_1LF0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22730698). vm_cast_no_check (eq_refl (Some true)). Qed.
