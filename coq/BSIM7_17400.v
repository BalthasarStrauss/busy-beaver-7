(* BSIM7_17400.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17400) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546803478066 ops=22329958 p=12 *)
Lemma bsim_17400_00 : halts (TM_from_str "1RB0RB_1LC1RG_1LD1LC_1RE0LC_0RA1RF_1RE0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22329974). vm_cast_no_check (eq_refl (Some true)). Qed.
