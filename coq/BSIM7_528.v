(* BSIM7_528.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240714363 ops=26166416 p=12 *)
Lemma bsim_528_00 : halts (TM_from_str "1RB0LG_1RC1LC_1LD0RD_1RF1LE_1RF1LD_---1RA_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54188640717 ops=26166416 p=12 *)
Lemma bsim_528_01 : halts (TM_from_str "1RB0LG_1RC1LE_1LD0RE_1RB1LD_1RF1RF_---1RA_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72240730895 ops=26166416 p=12 *)
Lemma bsim_528_02 : halts (TM_from_str "1RB1LA_1RC1LD_1LA0RD_1RE0RB_---1RF_1RB0LG_0RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
