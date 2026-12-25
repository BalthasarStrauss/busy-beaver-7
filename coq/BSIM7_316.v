(* BSIM7_316.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25854596630709 ops=20430486 p=12 *)
Lemma bsim_316_00 : halts (TM_from_str "1RB0RD_1LC0RA_1LE1LA_1RA0LB_0LF1LD_---1LG_1RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20430502). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4052605712516 ops=21152142 p=12 *)
Lemma bsim_316_01 : halts (TM_from_str "1RB1RG_1RC0RB_0RD0RA_1RE0RB_1LF0LC_0LA0LE_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21152158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14447912028817 ops=21256431 p=10 *)
Lemma bsim_316_02 : halts (TM_from_str "1RB0LA_1LB1RC_1RE0LD_1LA0LD_0RF0LD_1RG1LG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21256447). vm_cast_no_check (eq_refl (Some true)). Qed.
