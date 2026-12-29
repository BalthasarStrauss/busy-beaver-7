(* BSIM7_789.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 789) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184684492425 ops=1526278 p=12 *)
Lemma bsim_789_00 : halts (TM_from_str "1RB0LA_0RC---_0LD1RE_1LA0RF_1RD1LA_1LB0RG_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597863 ops=1526278 p=12 *)
Lemma bsim_789_01 : halts (TM_from_str "1RB0LA_0RC---_0LD1RE_1LA0RF_1RD1LA_1RE0RG_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718947 ops=1526278 p=12 *)
Lemma bsim_789_02 : halts (TM_from_str "1RB0LA_1RC---_0LD0LE_1RE1LA_1LA0RF_1RD0RG_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526294). vm_cast_no_check (eq_refl (Some true)). Qed.
