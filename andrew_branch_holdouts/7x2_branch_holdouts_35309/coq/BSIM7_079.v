(* BSIM7_079.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 79) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15057859183 ops=367235 p=10 *)
Lemma bsim_079_00 : halts (TM_from_str "1RB1LC_1RC1RE_1RD0LC_1LA0RA_0LA0RF_1LD0RG_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 367251). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15057724785 ops=367235 p=10 *)
Lemma bsim_079_01 : halts (TM_from_str "1RB1LC_1RC1RE_1RD0LC_1LA0RA_0LA0RF_1LD1RG_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 367251). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19563662471 ops=373261 p=12 *)
Lemma bsim_079_02 : halts (TM_from_str "1RB1LG_1RC1RE_1LD0RE_1LB0LD_1RA0RF_0LA1RG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 373277). vm_cast_no_check (eq_refl (Some true)). Qed.
