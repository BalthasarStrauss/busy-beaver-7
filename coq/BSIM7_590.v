(* BSIM7_590.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211182366316 ops=55122396 p=12 *)
Lemma bsim_590_00 : halts (TM_from_str "1RB1RA_1LC0RG_---1RD_1LF0LE_1LB1LD_1LA0RE_0LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55122412). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211210448119 ops=55138152 p=12 *)
Lemma bsim_590_01 : halts (TM_from_str "1RB1RA_1RC0RC_0LD1RB_1LF0LE_1LG1LD_1LA0RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55138168). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211236770063 ops=55149844 p=12 *)
Lemma bsim_590_02 : halts (TM_from_str "1RB1RA_1RC0RC_0LD1RB_1LF0LE_1LG1LD_1LA0RE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55149860). vm_cast_no_check (eq_refl (Some true)). Qed.
