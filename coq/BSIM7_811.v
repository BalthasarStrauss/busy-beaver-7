(* BSIM7_811.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241473065323 ops=29963270 p=8 *)
Lemma bsim_811_00 : halts (TM_from_str "1RB1RC_1LA0RA_0RB1LD_1LB0LE_1LF0LG_0RF0LB_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963286). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19581914744 ops=30115518 p=6 *)
Lemma bsim_811_01 : halts (TM_from_str "1RB0LE_1RC0RD_0LD0RA_0RE1LC_1LF0RG_0LA0LC_1LF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30115534). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=260848447198528 ops=30154451 p=12 *)
Lemma bsim_811_02 : halts (TM_from_str "1RB1RA_1LC0RD_1LA0LD_1LE0LF_0RF1LF_1RG1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30154467). vm_cast_no_check (eq_refl (Some true)). Qed.
