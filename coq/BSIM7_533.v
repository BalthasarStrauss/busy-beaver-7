(* BSIM7_533.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54188917267 ops=26450485 p=12 *)
Lemma bsim_533_00 : halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_0RA1LF_1RA---_0LG0LD_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90280395535 ops=26450485 p=12 *)
Lemma bsim_533_01 : halts (TM_from_str "1RB1RG_0LC0RE_0LD1LC_0RA1LF_1RA---_0LA0RG_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54214775602 ops=26450485 p=12 *)
Lemma bsim_533_02 : halts (TM_from_str "1RB1RG_0LC0RF_---1LD_0LE1RF_0RA1LG_1RA1LC_0LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26450501). vm_cast_no_check (eq_refl (Some true)). Qed.
