(* BSIM7_701.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45608689364 ops=33700847 p=12 *)
Lemma bsim_701_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LE1RD_0RC0RE_1LA0LC_0LE0LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33700863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=124211316985084 ops=33711071 p=10 *)
Lemma bsim_701_01 : halts (TM_from_str "1RB0LG_0RC---_0RD1RF_1LD1RE_0RA1RC_1LA0RD_0LA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33711087). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=198352028095520 ops=33747975 p=12 *)
Lemma bsim_701_02 : halts (TM_from_str "1RB---_1LC0LF_0RD1RC_1RE1LD_0RF1RG_1LG1RA_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33747991). vm_cast_no_check (eq_refl (Some true)). Qed.
