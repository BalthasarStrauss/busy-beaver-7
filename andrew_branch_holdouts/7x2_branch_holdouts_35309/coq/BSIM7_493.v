(* BSIM7_493.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10075118554 ops=885938 p=10 *)
Lemma bsim_493_00 : halts (TM_from_str "1RB0LE_0RC---_1LD0LA_1RE1LG_1LC0RF_1LE0RC_1LB1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 885954). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10075118554 ops=885938 p=10 *)
Lemma bsim_493_01 : halts (TM_from_str "1RB0LE_0RC---_1LD0LA_1RE1LG_1LC0RF_1LE0RC_1RB1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 885954). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32317146245 ops=907439 p=12 *)
Lemma bsim_493_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0LG_1LE1LD_1RA0LD_0LG0RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.
