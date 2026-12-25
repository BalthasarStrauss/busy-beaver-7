(* BSIM7_814.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28469064662 ops=31171272 p=12 *)
Lemma bsim_814_00 : halts (TM_from_str "1RB1LF_1LC1RA_1RE1LD_0LB0LF_1RE0RC_0LG1LD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31171288). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32071945323408 ops=31216435 p=3 *)
Lemma bsim_814_01 : halts (TM_from_str "1RB0LD_1RC1LG_0RD0RB_1LE1RF_0LA1RA_0LC0RE_1LA---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 31216451). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43030589466169 ops=31329140 p=10 *)
Lemma bsim_814_02 : halts (TM_from_str "1RB1RE_1RC1RB_0RD1LF_1RE1RG_1LC0RA_0LC0LF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31329156). vm_cast_no_check (eq_refl (Some true)). Qed.
