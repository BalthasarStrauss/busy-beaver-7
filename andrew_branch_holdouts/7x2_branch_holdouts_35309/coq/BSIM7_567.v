(* BSIM7_567.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62095651929 ops=1159521 p=12 *)
Lemma bsim_567_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1159537). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62095651927 ops=1159521 p=12 *)
Lemma bsim_567_01 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1159537). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70958708711 ops=1160715 p=12 *)
Lemma bsim_567_02 : halts (TM_from_str "1RB1LC_1RC---_1RD0LA_1LE1LD_0RF0LD_0RA0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1160731). vm_cast_no_check (eq_refl (Some true)). Qed.
