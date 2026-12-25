(* BSIM7_869.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 869) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100520098281 ops=23614705 p=9 *)
Lemma bsim_869_00 : halts (TM_from_str "1RB0RA_1LC0RA_0RE1LD_0LE---_0LF1LG_0LB0RA_1RA1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38573825414305 ops=23663902 p=12 *)
Lemma bsim_869_01 : halts (TM_from_str "1RB0LE_1RC1LF_1LD0RC_0LA1LA_0LB1RG_---1LC_0RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23663918). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63045253932207 ops=23929007 p=10 *)
Lemma bsim_869_02 : halts (TM_from_str "1RB0RA_1LC0LC_1RD1LB_1RG0RE_0LB1RF_1RA1RB_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23929023). vm_cast_no_check (eq_refl (Some true)). Qed.
