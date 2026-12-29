(* BSIM7_561.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64967671698 ops=1124999 p=12 *)
Lemma bsim_561_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG1LE_0LF---_1LC1LE_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1125015). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=112811507432 ops=1136536 p=12 *)
Lemma bsim_561_01 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_0LG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1136552). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=112811507430 ops=1136536 p=12 *)
Lemma bsim_561_02 : halts (TM_from_str "1RB0LD_1RC1RB_0RD0RF_0LE1LA_1LA1LG_0RB---_1LG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1136552). vm_cast_no_check (eq_refl (Some true)). Qed.
