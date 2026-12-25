(* BSIM7_129.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 129) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56932052418 ops=25457880 p=12 *)
Lemma bsim_129_00 : halts (TM_from_str "1RB1LG_1RC1RF_0LD1RB_---1LE_0LA0LB_0RB1LE_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25457896). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=120525695562 ops=28368284 p=12 *)
Lemma bsim_129_01 : halts (TM_from_str "1RB1LA_1LC0RD_1RA0LB_1RE1RC_1LF0LA_1LG1LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28368300). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108435614627 ops=51814504 p=12 *)
Lemma bsim_129_02 : halts (TM_from_str "1RB1RC_1RC0LC_0LD0RE_1RG1LE_0LA0RF_---1LD_1LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51814520). vm_cast_no_check (eq_refl (Some true)). Qed.
