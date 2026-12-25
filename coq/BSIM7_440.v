(* BSIM7_440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48579225127 ops=88074502 p=12 *)
Lemma bsim_440_00 : halts (TM_from_str "1RB1LA_0RC0RF_0LD1RD_1LE0LB_0RA0LC_1RE1RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88074518). vm_cast_no_check (eq_refl (Some true)). Qed.
