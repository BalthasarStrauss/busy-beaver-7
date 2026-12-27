(* BSIM7_2090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29978113541379 ops=29850719 p=12 *)
Lemma bsim_2090_00 : halts (TM_from_str "1RB0LC_1RC0RA_1LD0RD_1RF1LE_1RE1LB_1RA1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850735). vm_cast_no_check (eq_refl (Some true)). Qed.
