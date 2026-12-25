(* BSIM7_906.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=239809391143128 ops=42790408 p=12 *)
Lemma bsim_906_00 : halts (TM_from_str "1RB0RA_1LC1RA_1LD1LB_0LE0RF_1RA1LF_0LG0RC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42790424). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33150165925 ops=42967402 p=12 *)
Lemma bsim_906_01 : halts (TM_from_str "1RB1LD_1LB1RC_1LA0RB_1RE---_1LF0RE_1LG1LC_0LF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42967418). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101037710227428 ops=43355623 p=12 *)
Lemma bsim_906_02 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RC_1LE0LF_0LA0LE_0RA0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43355639). vm_cast_no_check (eq_refl (Some true)). Qed.
