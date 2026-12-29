(* BSIM7_003.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=7307780512 ops=181462 p=12 *)
Lemma bsim_003_00 : ~ halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_0RG1RE_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 181478). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 CYC steps=4775744514 ops=190917 p=6 *)
Lemma bsim_003_01 : ~ halts (TM_from_str "1RB1RG_0RC0RF_1RD0RA_1LE0LD_1RC0LD_1RA---_0RE1LA") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 190933). vm_cast_no_check (eq_refl (Some false)). Qed.
