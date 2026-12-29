(* BSIM7_973.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=398921621291 ops=1912201 p=12 *)
Lemma bsim_973_00 : halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_0LE1LF_0RF0RC_1LB---_1LE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1912217). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=349056495075 ops=1912201 p=12 *)
Lemma bsim_973_01 : halts (TM_from_str "1RB0RA_1LC0LG_1RA0LD_0LE1LF_0RF0RC_1LB---_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1912217). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199540319936 ops=1926139 p=12 *)
Lemma bsim_973_02 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD0LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926155). vm_cast_no_check (eq_refl (Some true)). Qed.
