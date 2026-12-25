(* BSIM7_365.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85548209715707 ops=20707634 p=12 *)
Lemma bsim_365_00 : halts (TM_from_str "1RB0LA_1LC0RB_1LD0RB_0LE---_1RF1LF_1LG1LC_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20707650). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=623352284978 ops=22756855 p=10 *)
Lemma bsim_365_01 : halts (TM_from_str "1RB0LC_0RC0RB_1LD1LG_0LE0RE_1LF0LD_1LA1LA_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22756871). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=111862920381483 ops=32826229 p=12 *)
Lemma bsim_365_02 : halts (TM_from_str "1RB0LF_1RC0RB_0LD0LE_0LA1LD_---0RA_0RG0LC_0RG1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32826245). vm_cast_no_check (eq_refl (Some true)). Qed.
