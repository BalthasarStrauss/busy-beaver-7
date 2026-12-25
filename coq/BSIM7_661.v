(* BSIM7_661.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38070392994 ops=31176050 p=12 *)
Lemma bsim_661_00 : halts (TM_from_str "1RB1RG_1RC1LF_1LD1LE_---1LC_0RF0RB_1LG1RE_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31176066). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=122472505704 ops=31407556 p=8 *)
Lemma bsim_661_01 : halts (TM_from_str "1RB0LC_1RC1RF_0LD1LF_1LG0RE_1LA1LE_1LA0RD_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31407572). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62466362719 ops=31429988 p=12 *)
Lemma bsim_661_02 : halts (TM_from_str "1RB1RE_0LC1RA_1LE0RD_1RC1RG_---0LF_1LA0LD_0LB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31430004). vm_cast_no_check (eq_refl (Some true)). Qed.
