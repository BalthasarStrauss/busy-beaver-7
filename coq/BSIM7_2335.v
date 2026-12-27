(* BSIM7_2335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50669799945146 ops=32504351 p=6 *)
Lemma bsim_2335_00 : halts (TM_from_str "1RB1RF_1RC1RE_1LD0LC_0RE1LC_1LA1RE_---0RG_1RA0RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 32504367). vm_cast_no_check (eq_refl (Some true)). Qed.
