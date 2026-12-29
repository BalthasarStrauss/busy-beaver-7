(* BSIM7_948.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153906359499 ops=1632993 p=12 *)
Lemma bsim_948_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1RG1LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125984479 ops=1632993 p=12 *)
Lemma bsim_948_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE0LG_0LA1LE_1RG1LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633009). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123130148494 ops=1632995 p=12 *)
Lemma bsim_948_02 : halts (TM_from_str "1RB0LB_1LC0RC_0LG1RD_1RF1LE_0LE0LD_1RA0RB_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633011). vm_cast_no_check (eq_refl (Some true)). Qed.
