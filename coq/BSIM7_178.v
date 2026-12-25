(* BSIM7_178.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 178) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57550960593 ops=26292807 p=12 *)
Lemma bsim_178_00 : halts (TM_from_str "1RB1RF_0LC1RC_1RD1LC_---0RE_1RA1LF_0RG0LE_1LB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26292823). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773918547906 ops=30254025 p=12 *)
Lemma bsim_178_01 : halts (TM_from_str "1RB0RA_1LC0RA_0RC1LD_1LE---_0LF0LD_1LG0RC_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254041). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=147279481715988 ops=30293332 p=12 *)
Lemma bsim_178_02 : halts (TM_from_str "1RB0RA_1LC1LD_1LE0LD_1LC1RA_1LF---_1RB1LG_0LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30293348). vm_cast_no_check (eq_refl (Some true)). Qed.
