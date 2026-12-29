(* BSIM7_995.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199210893943 ops=1970375 p=12 *)
Lemma bsim_995_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG1LE_0LF---_1LC1LD_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1970391). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199210893951 ops=1970375 p=12 *)
Lemma bsim_995_01 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG1LE_0LF---_1LC1RG_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1970391). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=145659398683 ops=1970670 p=12 *)
Lemma bsim_995_02 : halts (TM_from_str "1RB0LA_1RC1RG_0LD1LC_1RG1LE_1LC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1970686). vm_cast_no_check (eq_refl (Some true)). Qed.
