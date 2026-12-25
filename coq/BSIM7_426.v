(* BSIM7_426.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=288718080052 ops=51795609 p=12 *)
Lemma bsim_426_00 : halts (TM_from_str "1RB1LB_1RC1RE_1LD1LE_1LA0LD_1RB0RF_---0RG_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51795625). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=562950087640439 ops=71369740 p=12 *)
Lemma bsim_426_01 : halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1RE0LC_1LA0LF_1RA1LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71369756). vm_cast_no_check (eq_refl (Some true)). Qed.
