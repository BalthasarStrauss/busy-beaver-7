(* BSIM7_926.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 926) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123283201742 ops=24882514 p=10 *)
Lemma bsim_926_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD1LC_1RB1LF_1RD1LA_---0LG_1RG0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882530). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=149697200943 ops=25048937 p=12 *)
Lemma bsim_926_01 : halts (TM_from_str "1RB0LE_0RC1RA_0LD---_0RE1LA_1LF1RD_1LA0LG_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25048953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35763800761653 ops=25091146 p=12 *)
Lemma bsim_926_02 : halts (TM_from_str "1RB0LA_1LC1RD_1RF1LA_0RC1RE_0LB0RG_1RA0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25091162). vm_cast_no_check (eq_refl (Some true)). Qed.
