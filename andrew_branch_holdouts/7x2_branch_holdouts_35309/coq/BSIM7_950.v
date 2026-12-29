(* BSIM7_950.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153908921958 ops=1632995 p=12 *)
Lemma bsim_950_00 : halts (TM_from_str "1RB0LG_1LC0RC_1LF1RD_1RF1LE_0LE0LD_1RA0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633011). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92348171930 ops=1632995 p=12 *)
Lemma bsim_950_01 : halts (TM_from_str "1RB0LG_1LC0RC_1RA1RD_1RF1LE_0LE0LD_1RA0RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633011). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92348171930 ops=1632995 p=12 *)
Lemma bsim_950_02 : halts (TM_from_str "1RB0LG_1LC0RC_1RA1RD_1RF1LE_0LE0LD_1RA0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633011). vm_cast_no_check (eq_refl (Some true)). Qed.
