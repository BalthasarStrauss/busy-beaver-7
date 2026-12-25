(* BSIM7_572.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 572) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125608974053 ops=48031275 p=12 *)
Lemma bsim_572_00 : halts (TM_from_str "1RB1RE_1LC1RF_0LE1RD_1LE1LD_1RA1LF_0RA0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031291). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125608974053 ops=48031275 p=12 *)
Lemma bsim_572_01 : halts (TM_from_str "1RB1RF_1LC1RG_0RD1LC_---1LE_1LF0LF_1RA1LG_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031291). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125609020970 ops=48031670 p=12 *)
Lemma bsim_572_02 : halts (TM_from_str "1RB1RE_1LC1RF_1LD1LC_0LE1LF_1RA1LF_0RA0RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48031686). vm_cast_no_check (eq_refl (Some true)). Qed.
