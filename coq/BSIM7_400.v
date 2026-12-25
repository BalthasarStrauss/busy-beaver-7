(* BSIM7_400.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10304451173020 ops=31295078 p=12 *)
Lemma bsim_400_00 : halts (TM_from_str "1RB0LA_1RC1LE_1RD1RF_0LE1RE_1LB0LB_---0RG_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31295094). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=79532676538837 ops=34399110 p=12 *)
Lemma bsim_400_01 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_0LG0LE_1RE1LC_---0RG_1LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34399126). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2184001192234 ops=34869171 p=12 *)
Lemma bsim_400_02 : halts (TM_from_str "1RB0RG_1LC0RE_0LE1RD_0LA1LE_1RF0LB_0RD0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34869187). vm_cast_no_check (eq_refl (Some true)). Qed.
