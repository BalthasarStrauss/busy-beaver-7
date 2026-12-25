(* BSIM7_116.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1072054458495 ops=86553536 p=12 *)
Lemma bsim_116_00 : halts (TM_from_str "1RB0RA_0RC0RG_1RD1LD_1LE---_1LG0LF_0RD1LD_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86553552). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1812574360000500 ops=87074232 p=12 *)
Lemma bsim_116_01 : halts (TM_from_str "1RB1LG_1LC1LB_1LD1RD_1RE0LB_1RA0RF_1RC0RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 87074248). vm_cast_no_check (eq_refl (Some true)). Qed.
