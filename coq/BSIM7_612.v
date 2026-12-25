(* BSIM7_612.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=247754482867 ops=63294153 p=12 *)
Lemma bsim_612_00 : halts (TM_from_str "1RB1RG_1LC1LD_1LA0LB_1RF1LE_0LD0LA_0RG---_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63294169). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=168000864375 ops=63585239 p=12 *)
Lemma bsim_612_01 : halts (TM_from_str "1RB1RG_1LC1RA_1LE1LD_0LB0LC_0RF1LD_---1RE_1LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63585255). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=168000864375 ops=63585239 p=12 *)
Lemma bsim_612_02 : halts (TM_from_str "1RB1RG_1LC1RA_1LE1LD_0LB0LC_0RF1LD_---1RE_1LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63585255). vm_cast_no_check (eq_refl (Some true)). Qed.
