(* BSIM7_894.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153995052936 ops=34488160 p=12 *)
Lemma bsim_894_00 : halts (TM_from_str "1RB1RG_1RC1RF_0LD1LF_1LE1LD_0LA1LC_---1RG_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34488176). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66068583499453 ops=34835457 p=12 *)
Lemma bsim_894_01 : halts (TM_from_str "1RB1LC_0LA1RE_1RD0LF_0LE0RD_1RC1LE_0LG1LB_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34835473). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66719865233533 ops=35231354 p=12 *)
Lemma bsim_894_02 : halts (TM_from_str "1RB1RD_0LC---_1LF1RD_0RE1RG_1RC1LE_1LD0LF_0RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35231370). vm_cast_no_check (eq_refl (Some true)). Qed.
