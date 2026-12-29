(* BSIM7_991.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=398931405930 ops=1942801 p=12 *)
Lemma bsim_991_00 : halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_0LG1LE_1LC---_1LG0RD_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1942817). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=349065056636 ops=1942801 p=12 *)
Lemma bsim_991_01 : halts (TM_from_str "1RB0LD_1RC0RB_1LA0LF_0LG1LE_1LC---_1LG0RE_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1942817). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=149849240447 ops=1947694 p=12 *)
Lemma bsim_991_02 : halts (TM_from_str "1RB1RG_1RC0LG_1LD---_1LE1LD_1LF1LE_1RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1947710). vm_cast_no_check (eq_refl (Some true)). Qed.
