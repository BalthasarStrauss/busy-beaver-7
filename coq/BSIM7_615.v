(* BSIM7_615.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158250448450 ops=65000952 p=12 *)
Lemma bsim_615_00 : halts (TM_from_str "1RB1RD_1LC0RE_1RA1LC_1RA0LE_0RF1LD_1RG1LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158220345398 ops=65000952 p=12 *)
Lemma bsim_615_01 : halts (TM_from_str "1RB1RD_1LC0RE_1RA1LC_1RA0LE_0RF1LD_1RG1LD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158160149376 ops=65000952 p=12 *)
Lemma bsim_615_02 : halts (TM_from_str "1RB1RD_1LC0RE_1RA1LC_1RA0LE_1RF1LD_1RG1RD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
