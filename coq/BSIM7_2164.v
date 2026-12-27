(* BSIM7_2164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117403945758 ops=30617491 p=12 *)
Lemma bsim_2164_00 : halts (TM_from_str "1RB1RG_1RC1RB_1LD0LE_1LA1LC_1RF1RD_0LD1RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30617507). vm_cast_no_check (eq_refl (Some true)). Qed.
