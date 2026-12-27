(* BSIM7_3158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107642112275155 ops=37901630 p=12 *)
Lemma bsim_3158_00 : halts (TM_from_str "1RB1LC_1LC1RE_1LA0RD_0RA0LB_---0RF_0RG1RG_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37901646). vm_cast_no_check (eq_refl (Some true)). Qed.
