(* BSIM7_915.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92813005013056 ops=21908161 p=11 *)
Lemma bsim_915_00 : halts (TM_from_str "1RB0LE_1LC1RF_---1LD_1LE0RG_0RA0LD_0RD1RE_1RA0RC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 21908177). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42246114095949 ops=22237573 p=12 *)
Lemma bsim_915_01 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0RC_1RB0LE_0LC0LE_0RA1RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22237589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20405234369278 ops=22333624 p=12 *)
Lemma bsim_915_02 : halts (TM_from_str "1RB0LD_1LC0LC_0LA0RA_1LE0RF_1RF1LB_---0RG_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22333640). vm_cast_no_check (eq_refl (Some true)). Qed.
