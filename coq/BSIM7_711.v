(* BSIM7_711.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80279624799102 ops=35556215 p=8 *)
Lemma bsim_711_00 : halts (TM_from_str "1RB1LF_0RC1LD_1LA0RD_0LA1LE_1RC0LB_1LG1LB_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35556231). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46167237149925 ops=35666284 p=12 *)
Lemma bsim_711_01 : halts (TM_from_str "1RB1RA_1RC0RB_0LD0LA_---1LE_0LF1LE_1LG1LD_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666300). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34625528654856 ops=35666302 p=12 *)
Lemma bsim_711_02 : halts (TM_from_str "1RB0RG_1LB1LC_0RD1LG_---1RE_0RF1LF_1RA1RD_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666318). vm_cast_no_check (eq_refl (Some true)). Qed.
