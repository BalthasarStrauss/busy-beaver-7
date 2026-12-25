(* BSIM7_828.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127175576135 ops=40025925 p=12 *)
Lemma bsim_828_00 : halts (TM_from_str "1RB1LD_1RC0LA_0LA0RG_1RE1LA_---0RF_1RB1RC_1LG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40025941). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30821405187723 ops=40496479 p=8 *)
Lemma bsim_828_01 : halts (TM_from_str "1RB1LA_0RC1LC_1RD0LA_1LA1RE_0RG0RF_1LB1RE_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=206363576243297 ops=41001444 p=12 *)
Lemma bsim_828_02 : halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0LD_1RF1LD_0RD0LG_1RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41001460). vm_cast_no_check (eq_refl (Some true)). Qed.
