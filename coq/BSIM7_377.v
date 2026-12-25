(* BSIM7_377.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62447032350 ops=31417829 p=12 *)
Lemma bsim_377_00 : halts (TM_from_str "1RB1RC_1LC0RA_0RA0LD_1LE0LA_1RF0RG_0LD1RE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83233038351 ops=31438399 p=12 *)
Lemma bsim_377_01 : halts (TM_from_str "1RB1RG_0LC1RA_1LE0LD_1RC1RE_0RD0LF_1LA0LD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31438415). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=94254380871628 ops=32792772 p=12 *)
Lemma bsim_377_02 : halts (TM_from_str "1RB0RC_1LB0RA_1LD1RD_1LE1RB_1LA1LF_0LE0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32792788). vm_cast_no_check (eq_refl (Some true)). Qed.
