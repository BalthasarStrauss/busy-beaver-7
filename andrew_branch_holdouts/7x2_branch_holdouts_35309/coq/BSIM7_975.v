(* BSIM7_975.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 975) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199540319932 ops=1926139 p=12 *)
Lemma bsim_975_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926155). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199542766572 ops=1926140 p=12 *)
Lemma bsim_975_01 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926156). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199540319973 ops=1926141 p=12 *)
Lemma bsim_975_02 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0LE_0LA1LD_1LF0RA_0LD1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926157). vm_cast_no_check (eq_refl (Some true)). Qed.
