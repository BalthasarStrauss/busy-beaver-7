(* BSIM7_995.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153697060316865 ops=35063797 p=12 *)
Lemma bsim_995_00 : halts (TM_from_str "1RB0RG_0LC1LE_1LG0RD_0LE---_1LF1LD_1LB0RE_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35063813). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102464728091779 ops=35073017 p=12 *)
Lemma bsim_995_01 : halts (TM_from_str "1RB0LE_1RC0RF_0RD1RF_1RE1RB_1LA0LE_1RB0RG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073033). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62207605052310 ops=35085228 p=12 *)
Lemma bsim_995_02 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_0LE0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35085244). vm_cast_no_check (eq_refl (Some true)). Qed.
