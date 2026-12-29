(* BSIM7_612.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153907000201 ops=1486253 p=12 *)
Lemma bsim_612_00 : halts (TM_from_str "1RB0RG_1RC1LD_1LD0RA_1RE0LD_0RF---_0LC1RB_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153908121285 ops=1486253 p=12 *)
Lemma bsim_612_01 : halts (TM_from_str "1RB0RG_1RC1LD_1LD0RA_1RE0LD_1RF---_0LB0LC_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486269). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153908601598 ops=1486253 p=12 *)
Lemma bsim_612_02 : halts (TM_from_str "1RB1RA_1RC0LG_1LD0RE_0RA1LE_0LD1RF_0RA0LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486269). vm_cast_no_check (eq_refl (Some true)). Qed.
