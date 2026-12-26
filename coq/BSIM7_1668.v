(* BSIM7_1668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53026496379358 ops=24257485 p=12 *)
Lemma bsim_1668_00 : halts (TM_from_str "1RB0RF_1LC1RD_1LD0LC_1RE1LG_0RA0LB_0RC1RA_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24257501). vm_cast_no_check (eq_refl (Some true)). Qed.
