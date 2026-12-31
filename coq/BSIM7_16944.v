(* BSIM7_16944.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2539039259156 ops=23390221 p=10 *)
Lemma bsim_16944_00 : halts (TM_from_str "1RB0RE_0LC1RF_0LD1LC_1RD1RA_1LB1RE_---0RG_0RE0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23390237). vm_cast_no_check (eq_refl (Some true)). Qed.
