(* BSIM7_923.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301557134093 ops=24246707 p=12 *)
Lemma bsim_923_00 : halts (TM_from_str "1RB---_1LC0LB_1LF0RD_1RC0RE_1RC0LA_0LG0RB_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7301549491105 ops=24246707 p=12 *)
Lemma bsim_923_01 : halts (TM_from_str "1RB---_1LC0LD_1LE0RD_1RC0RD_0LF0RF_1LG0LB_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24246723). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=9437520516471 ops=24332449 p=12 *)
Lemma bsim_923_02 : halts (TM_from_str "1RB1LD_1RC1RG_0LD1LF_1RE0LD_0LC0RA_0RA1LD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24332465). vm_cast_no_check (eq_refl (Some true)). Qed.
