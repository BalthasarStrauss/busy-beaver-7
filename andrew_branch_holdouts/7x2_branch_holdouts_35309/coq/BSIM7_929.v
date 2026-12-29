(* BSIM7_929.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92343847711 ops=1568933 p=12 *)
Lemma bsim_929_00 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE1LG_1LF1LD_0LA0RA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343207103 ops=1568933 p=12 *)
Lemma bsim_929_01 : halts (TM_from_str "1RB1LE_0RC0RB_0RD1RB_0LE1LG_1LF1LD_0LA1LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343367243 ops=1568933 p=12 *)
Lemma bsim_929_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA0RA_1LD1LF_0LE0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1568949). vm_cast_no_check (eq_refl (Some true)). Qed.
