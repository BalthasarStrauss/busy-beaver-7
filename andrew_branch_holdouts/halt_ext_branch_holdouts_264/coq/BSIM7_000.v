(* BSIM7_000.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 0) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13526176618 ops=221327 p=11 *)
Lemma bsim_000_00 : halts (TM_from_str "1RB0RB_1RC0RF_0LD1LC_0RE0LC_1RA1LF_0RG0RD_1RD---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 221343). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13526176620 ops=221328 p=11 *)
Lemma bsim_000_01 : halts (TM_from_str "1RB0RB_1RC0RF_0LD1LC_0RE0LC_1RA0RG_0RG0RD_1RD---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 221344). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13526176640 ops=221328 p=11 *)
Lemma bsim_000_02 : halts (TM_from_str "1RB0RB_1RC0RF_0LD1LC_0RE0LC_1RA1LG_0RG0RD_1RD---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 221344). vm_cast_no_check (eq_refl (Some true)). Qed.
