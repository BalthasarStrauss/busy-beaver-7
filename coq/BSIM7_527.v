(* BSIM7_527.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188653065 ops=26166416 p=12 *)
Lemma bsim_527_00 : halts (TM_from_str "1RB0LF_1RC1RA_1LD0RD_1RE1LD_---1RA_0RB1RG_0LG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54208063202 ops=26166416 p=12 *)
Lemma bsim_527_01 : halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_0RE1LD_---1LA_0RB1LG_0RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54201606933 ops=26166416 p=12 *)
Lemma bsim_527_02 : halts (TM_from_str "1RB0LF_1RC1RA_1LD1LF_0RE1LD_---1LA_0RB1RG_0LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
