(* BSIM7_269.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767251 ops=907439 p=12 *)
Lemma bsim_269_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907439 p=12 *)
Lemma bsim_269_01 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767251 ops=907439 p=12 *)
Lemma bsim_269_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.
