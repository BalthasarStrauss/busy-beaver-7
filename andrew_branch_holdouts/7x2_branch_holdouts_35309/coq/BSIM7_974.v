(* BSIM7_974.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199540319938 ops=1926139 p=12 *)
Lemma bsim_974_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD0LG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926155). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199540319934 ops=1926139 p=12 *)
Lemma bsim_974_01 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926155). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199540319904 ops=1926139 p=12 *)
Lemma bsim_974_02 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926155). vm_cast_no_check (eq_refl (Some true)). Qed.
