(* BSIM7_372.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31751285830 ops=20701164 p=12 *)
Lemma bsim_372_00 : halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_1LC0LA_0LF---_1LA1RA_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20701180). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22905072431041 ops=29020660 p=12 *)
Lemma bsim_372_01 : halts (TM_from_str "1RB1LD_0RC0RB_1RD1LA_0LE0RE_1LA1RF_1LG---_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29020676). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=149099079041312 ops=38567487 p=10 *)
Lemma bsim_372_02 : halts (TM_from_str "1RB1RG_0RC0RD_1LB0LD_0LE0RE_1RF1LA_1RA---_1LG0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38567503). vm_cast_no_check (eq_refl (Some true)). Qed.
