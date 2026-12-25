(* BSIM7_167.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110559476917535 ops=49031813 p=12 *)
Lemma bsim_167_00 : halts (TM_from_str "1RB0RA_1LC0RA_0RC0LD_1LE0LF_1RB1LB_1LD1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49031829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=400294097516 ops=49921451 p=12 *)
Lemma bsim_167_01 : halts (TM_from_str "1RB1LF_1LC1RG_1LA1RD_1LE0LC_---1RA_1LD0LB_0RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49921467). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=201768456605905 ops=61530673 p=12 *)
Lemma bsim_167_02 : halts (TM_from_str "1RB0RF_1RC0RA_1RD---_1LE1LD_1LF0LD_1RG0RE_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61530689). vm_cast_no_check (eq_refl (Some true)). Qed.
