(* BSIM7_249.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305861038026 ops=74687632 p=12 *)
Lemma bsim_249_00 : halts (TM_from_str "1RB1LD_0RC0LE_1RD0LB_1LA0RF_0LG1RA_1LE0LB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74687648). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=200151253818634 ops=79533854 p=12 *)
Lemma bsim_249_01 : halts (TM_from_str "1RB0LG_1LC0RE_1RE1LD_0LB0RA_1LD0RF_1RE0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79533870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=607790074442736 ops=79852886 p=10 *)
Lemma bsim_249_02 : halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_0RE0LC_1RF0LD_0LA0RA_1LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 79852902). vm_cast_no_check (eq_refl (Some true)). Qed.
