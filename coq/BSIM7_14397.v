(* BSIM7_14397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48909369374 ops=25112513 p=12 *)
Lemma bsim_14397_00 : halts (TM_from_str "1RB0RF_0RC0LG_1LD0LF_1LD1RE_---1LC_1RA1RD_1RF1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.
