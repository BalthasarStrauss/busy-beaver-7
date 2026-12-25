(* BSIM7_676.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 676) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106940815682865 ops=22307463 p=12 *)
Lemma bsim_676_00 : halts (TM_from_str "1RB1LF_0RC0RA_0LD---_1RE1LG_1LA0RD_1RF0LD_0LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22307479). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20807288949034 ops=22361527 p=12 *)
Lemma bsim_676_01 : halts (TM_from_str "1RB---_1LC1RE_0RD0LC_0LB1RD_1RF1RA_0LF0RG_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22361543). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=78420522278 ops=22475150 p=12 *)
Lemma bsim_676_02 : halts (TM_from_str "1RB1LF_1RC1RA_0LD0RD_1RG0LE_1LA1LE_0LB0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22475166). vm_cast_no_check (eq_refl (Some true)). Qed.
