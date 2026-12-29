(* BSIM7_618.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125023520 ops=1507560 p=12 *)
Lemma bsim_618_00 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125023518 ops=1507560 p=12 *)
Lemma bsim_618_01 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461046 ops=1507560 p=12 *)
Lemma bsim_618_02 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LG_0LG0LF_1RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507576). vm_cast_no_check (eq_refl (Some true)). Qed.
