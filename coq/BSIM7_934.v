(* BSIM7_934.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129791140883698 ops=27744914 p=10 *)
Lemma bsim_934_00 : halts (TM_from_str "1RB1LC_1LC---_1RF1LD_1RE1LG_1LG0RC_1RE0LA_1RA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27744930). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84972124956 ops=28051834 p=12 *)
Lemma bsim_934_01 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1LE0RF_1LC1LA_0RG0RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28051850). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=84972125866 ops=28051858 p=12 *)
Lemma bsim_934_02 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1LE0RF_1LC1LA_1RG0RC_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28051874). vm_cast_no_check (eq_refl (Some true)). Qed.
